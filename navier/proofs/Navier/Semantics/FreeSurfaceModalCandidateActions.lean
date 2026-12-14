import Navier.Semantics.FreeSurfaceModalCandidateResidual

/-! Exact mass and strain changes when the stored curvature is reinterpreted. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateActions

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate FreeSurfaceModeFamily
  FreeSurfaceModeStateSpace FreeSurfaceModalCandidateLift
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable section

def longitudinalData (f : L2) : Data := WithLp.toLp 2 ![f, 0]

def massAction (p : Point) (k : Frequency) (f g : L2) : ℝ :=
  p.1.density * p.1.depth * inner ℝ (K (K f)) (K (K g)) +
    (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * inner ℝ (K f) (K g)

def strainAction (p : Point) (k : Frequency) (f g : L2) : ℝ :=
  (4 * p.1.viscosity / p.1.depth) * inner ℝ (K f) (K g) +
    (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
      inner ℝ (f + (waveNumber k * p.1.depth) ^ 2 • K (K f))
        (g + (waveNumber k * p.1.depth) ^ 2 • K (K g))

theorem massAction_realized (p : Point) (k : Frequency) (f g : L2) :
    inner ℝ (scalarInclusion p k (strainCoordinates p k (longitudinalData f)))
      (scalarInclusion p k (strainCoordinates p k (longitudinalData g))) = massAction p k f g := by
  rw [scalarInclusion_coordinates, scalarInclusion_coordinates]
  change inner ℝ (massMap p k (FreeSurfaceHilbert.primitiveData (longitudinalData f)))
    (massMap p k (FreeSurfaceHilbert.primitiveData (longitudinalData g))) = _
  rw [massMap_inner]
  simp only [FreeSurfaceHilbert.primitiveData_apply, longitudinalData,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, inner_zero_left, mul_zero, add_zero]
  rfl

theorem strainAction_realized (p : Point) (k : Frequency) (f g : L2) :
    inner ℝ (strainCoordinates p k (longitudinalData f))
      (strainCoordinates p k (longitudinalData g)) = strainAction p k f g := by
  change inner ℝ (strainMap p k (longitudinalData f)) (strainMap p k (longitudinalData g)) = _
  rw [strainMap_inner]
  simp only [longitudinalData, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, inner_zero_left, mul_zero, add_zero]
  rfl

theorem massAction_difference (p : Point) (k unit : Frequency) (isUnit : waveNumber unit = 1) (f g : L2) :
    massAction p k f g - massAction p unit f g =
      (p.1.density / p.1.depth) * ((waveNumber k ^ 2)⁻¹ - 1) * inner ℝ (K f) (K g) := by
  have h := (p.2.depth).ne'
  have lam := (waveNumber_pos k).ne'
  dsimp [massAction]
  rw [isUnit]
  field_simp
  ring

theorem strainAction_difference (p : Point) (k unit : Frequency) (isUnit : waveNumber unit = 1) (f g : L2) :
    strainAction p k f g - strainAction p unit f g =
      (p.1.viscosity / p.1.depth ^ 3) * ((waveNumber k ^ 2)⁻¹ - 1) * inner ℝ f g +
        (p.1.viscosity * p.1.depth) * (waveNumber k ^ 2 - 1) * inner ℝ (K (K f)) (K (K g)) := by
  have h := (p.2.depth).ne'
  have lam := (waveNumber_pos k).ne'
  dsimp [strainAction]
  rw [isUnit]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
  field_simp
  ring

end
end Navier.Semantics.FreeSurfaceModalCandidateActions
