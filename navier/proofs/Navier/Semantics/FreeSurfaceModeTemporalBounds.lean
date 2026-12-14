import Navier.Semantics.FreeSurfaceModeTraction

/-! Quantitative normal contact in the kinetic and viscous modal norms.
The bounds cover the complete vertical carriers and arbitrary positive parameters. -/

namespace Navier.Semantics.FreeSurfaceModeTemporalBounds

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeTraction
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem scalarTrace_sq_le_kinetic (p : Point) (k : Frequency) (u : ScalarH p k) :
    (scalarTrace p k u) ^ 2 ≤ (waveNumber k / p.1.density) * ‖u‖ ^ 2 := by
  let d := (massCoordinates p k).symm u
  have coordinates : massCoordinates p k d = u := (massCoordinates p k).apply_symm_apply u
  rw [← coordinates, scalarTrace_coordinates, massCoordinates_norm, massMap_norm_sq]
  have square := primitive_transverse_square (waveNumber k * p.1.depth) (d 0)
  have positiveDepth := p.2.depth
  have positiveDensity := p.2.density
  have positiveWave := waveNumber_pos k
  have lower : (waveNumber k * p.1.depth) * (trace (d 0)) ^ 2 ≤
      ‖d 0‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K (d 0)‖ ^ 2 := by
    rw [square]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have scaled := mul_le_mul_of_nonneg_left lower
    (show 0 ≤ 1 / (waveNumber k * p.1.depth) by positivity)
  have longitudinal : (trace (d 0)) ^ 2 ≤
      (waveNumber k / p.1.density) *
        ((p.1.density * p.1.depth) * ‖K (d 0)‖ ^ 2 +
          (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * ‖d 0‖ ^ 2) := by
    convert scaled using 1 <;> first | rfl | (field_simp [positiveDepth.ne', positiveDensity.ne', positiveWave.ne'] <;> ac_rfl)
  have transverse : 0 ≤ (waveNumber k / p.1.density) *
      ((p.1.density * p.1.depth) * ‖d 1‖ ^ 2) := by positivity
  nlinarith

/-- O(q/rho), rather than the O(q^2 h/rho) bound from the unweighted primitive trace. -/
theorem normalTrace_sq_le_kinetic (p : Point) (k : Frequency) (u : H p k) :
    ‖normalTrace p k u‖ ^ 2 ≤ (waveNumber k / p.1.density) * ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖scalarTrace p k (u i)‖ ^ 2 ≤ _
  simpa only [Real.norm_eq_abs, sq_abs] using scalarTrace_sq_le_kinetic p k (u i)

theorem normalVelocityTrace_sq_le_form (p : Point) (k : Frequency) (v : V p k) :
    ‖normalVelocityTrace p k v‖ ^ 2 ≤ ‖v‖ ^ 2 / (2 * p.1.viscosity * waveNumber k) := by
  have bound := velocity_trace_bound p k v
  have positiveViscosity := p.2.viscosity
  have positiveWave := waveNumber_pos k
  apply (le_div_iff₀ (by positivity : 0 < 2 * p.1.viscosity * waveNumber k)).mpr
  have longitudinal : 0 ≤ (2 * p.1.viscosity * waveNumber k) *
      ‖longitudinalVelocityTrace p k v‖ ^ 2 := by positivity
  have transverse : 0 ≤ (p.1.viscosity * waveNumber k) *
      ‖transverseVelocityTrace p k v‖ ^ 2 := by positivity
  nlinarith

end
end Navier.Semantics.FreeSurfaceModeTemporalBounds
