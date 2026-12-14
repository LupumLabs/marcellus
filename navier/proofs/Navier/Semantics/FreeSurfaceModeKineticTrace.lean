import Navier.Semantics.FreeSurfaceModeTraction

/-! Computable kinetic normal-trace bounds. Tangential top traces retain their
original form-space domain. -/

namespace Navier.Semantics.FreeSurfaceModeKineticTrace

open FreeSurfaceCellCertificate FreeSurfacePrimitive FreeSurfaceModeFamily
open FreeSurfaceModeTraction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem scalar_mass_norm_sq (p : Point) (k : Frequency) (v : ScalarH p k) :
    ‖v‖ ^ 2 = p.1.density * p.1.depth * ‖K ((massCoordinates p k).symm v 0)‖ ^ 2 +
      (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * ‖(massCoordinates p k).symm v 0‖ ^ 2 +
      p.1.density * p.1.depth * ‖(massCoordinates p k).symm v 1‖ ^ 2 := by
  have identity := massMap_norm_sq p k ((massCoordinates p k).symm v)
  rw [← massCoordinates_norm, ContinuousLinearEquiv.apply_symm_apply] at identity
  exact identity

private theorem scalar_trace_density (p : Point) (k : Frequency) (v : ScalarH p k) :
    (p.1.density / waveNumber k) * (scalarTrace p k v) ^ 2 ≤ ‖v‖ ^ 2 := by
  let d := (massCoordinates p k).symm v 0
  have rho := p.2.density
  have depth := p.2.depth
  have wave := waveNumber_pos k
  have square := primitive_transverse_square (waveNumber k * p.1.depth) d
  have base : waveNumber k * p.1.depth * (trace d) ^ 2 ≤
      ‖d‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K d‖ ^ 2 := by
    nlinarith [sq_nonneg ‖d - (waveNumber k * p.1.depth) • K d‖]
  have scaled := mul_le_mul_of_nonneg_left base
    (show 0 ≤ p.1.density / (waveNumber k ^ 2 * p.1.depth) by positivity)
  have left : p.1.density / (waveNumber k ^ 2 * p.1.depth) *
      (waveNumber k * p.1.depth * (trace d) ^ 2) =
        p.1.density / waveNumber k * (trace d) ^ 2 := by
    field_simp [wave.ne', depth.ne']
  have right : p.1.density / (waveNumber k ^ 2 * p.1.depth) *
      (‖d‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K d‖ ^ 2) =
        p.1.density * p.1.depth * ‖K d‖ ^ 2 +
          p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖d‖ ^ 2 := by
    field_simp [wave.ne', depth.ne']
    ring
  rw [left, right] at scaled
  change p.1.density / waveNumber k * (trace d) ^ 2 ≤ _
  rw [scalar_mass_norm_sq]
  change p.1.density / waveNumber k * (trace d) ^ 2 ≤
    p.1.density * p.1.depth * ‖K d‖ ^ 2 +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖d‖ ^ 2 + _
  exact scaled.trans (le_add_of_nonneg_right (by positivity))

/-- The normal trace is controlled in kinetic energy by the actual frequency. -/
theorem normalTrace_norm_sq_le (p : Point) (k : Frequency) (v : H p k) :
    ‖normalTrace p k v‖ ^ 2 ≤ waveNumber k / p.1.density * ‖v‖ ^ 2 := by
  have first := scalar_trace_density p k (v 0)
  have second := scalar_trace_density p k (v 1)
  have scaled : (p.1.density / waveNumber k) * ‖normalTrace p k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change p.1.density / waveNumber k *
      (‖scalarTrace p k (v 0)‖ ^ 2 + ‖scalarTrace p k (v 1)‖ ^ 2) ≤ _
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have rho := p.2.density
  have wave := waveNumber_pos k
  calc
    _ = (waveNumber k / p.1.density) *
        ((p.1.density / waveNumber k) * ‖normalTrace p k v‖ ^ 2) := by
      field_simp [wave.ne', rho.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left scaled (by positivity)

private theorem scalar_trace_depth (p : Point) (k : Frequency) (v : ScalarH p k) :
    (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * (scalarTrace p k v) ^ 2 ≤ ‖v‖ ^ 2 := by
  let d := (massCoordinates p k).symm v 0
  have bound := trace_bound d
  have square : (trace d) ^ 2 ≤ ‖d‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (trace d)) bound 2
  have scaled := mul_le_mul_of_nonneg_left square
    (div_nonneg p.2.density.le (mul_nonneg (sq_nonneg (waveNumber k)) p.2.depth.le))
  change p.1.density / (waveNumber k ^ 2 * p.1.depth) * (trace d) ^ 2 ≤ _
  rw [scalar_mass_norm_sq]
  change p.1.density / (waveNumber k ^ 2 * p.1.depth) * (trace d) ^ 2 ≤
    p.1.density * p.1.depth * ‖K d‖ ^ 2 +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖d‖ ^ 2 + _
  nlinarith [mul_nonneg (mul_nonneg p.2.density.le p.2.depth.le) (sq_nonneg ‖K d‖),
    mul_nonneg (mul_nonneg p.2.density.le p.2.depth.le)
      (sq_nonneg ‖(massCoordinates p k).symm v 1‖)]

theorem normalTrace_depth_norm_sq_le (p : Point) (k : Frequency) (v : H p k) :
    ‖normalTrace p k v‖ ^ 2 ≤ waveNumber k ^ 2 * p.1.depth / p.1.density * ‖v‖ ^ 2 := by
  have first := scalar_trace_depth p k (v 0)
  have second := scalar_trace_depth p k (v 1)
  have scaled : (p.1.density / (waveNumber k ^ 2 * p.1.depth)) *
      ‖normalTrace p k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change p.1.density / (waveNumber k ^ 2 * p.1.depth) *
      (‖scalarTrace p k (v 0)‖ ^ 2 + ‖scalarTrace p k (v 1)‖ ^ 2) ≤ _
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have rho := p.2.density
  have depth := p.2.depth
  have wave := waveNumber_pos k
  calc
    _ = (waveNumber k ^ 2 * p.1.depth / p.1.density) *
        ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) * ‖normalTrace p k v‖ ^ 2) := by
      field_simp [wave.ne', depth.ne', rho.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left scaled (by positivity)

theorem normalTrace_norm_le (p : Point) (k : Frequency) (v : H p k) :
    ‖normalTrace p k v‖ ≤ Real.sqrt (waveNumber k / p.1.density) * ‖v‖ := by
  have bound := normalTrace_norm_sq_le p k v
  have root := Real.sq_sqrt (div_nonneg (waveNumber_pos k).le p.2.density.le)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simpa only [mul_pow, root] using bound

def kineticLoad (p : Point) (k : Frequency) : H p k →L[ℝ] StrongDual ℝ (V p k) :=
  ((ContinuousLinearMap.compL ℝ (V p k) (H p k) ℝ).flip (inclusion p k)).comp (innerSL ℝ)

theorem kineticLoad_apply (p : Point) (k : Frequency) (h : H p k) (v : V p k) :
    kineticLoad p k h v = inner ℝ h (inclusion p k v) := rfl

theorem normalLoad_eq_kineticLoad (p : Point) (k : Frequency) (n : PhaseVector) :
    normalLoad p k n = kineticLoad p k (normalKineticInsert p k n) := by
  ext v
  exact normalLoad_kinetic_apply p k n v

theorem normalKineticInsert_norm_sq_le (p : Point) (k : Frequency) (n : PhaseVector) :
    ‖normalKineticInsert p k n‖ ^ 2 ≤ waveNumber k / p.1.density * ‖n‖ ^ 2 := by
  let h := normalKineticInsert p k n
  have pairing : inner ℝ h h = inner ℝ n (normalTrace p k h) :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have bound := (abs_real_inner_le_norm n (normalTrace p k h)).trans
    (mul_le_mul_of_nonneg_left (normalTrace_norm_le p k h) (norm_nonneg n))
  have square : ‖h‖ ^ 2 ≤ ‖n‖ * (Real.sqrt (waveNumber k / p.1.density) * ‖h‖) := by
    rw [← real_inner_self_eq_norm_sq, pairing]
    exact (le_abs_self _).trans bound
  have normBound : ‖h‖ ≤ Real.sqrt (waveNumber k / p.1.density) * ‖n‖ := by
    by_cases zero : ‖h‖ = 0
    · rw [zero]
      positivity
    · have positive := lt_of_le_of_ne (norm_nonneg h) (Ne.symm zero)
      nlinarith
  have root := Real.sq_sqrt (div_nonneg (waveNumber_pos k).le p.2.density.le)
  have squared := pow_le_pow_left₀ (norm_nonneg h) normBound 2
  simpa only [mul_pow, root] using squared

/-- A caller proves the actual projection orthogonality from its mass equations. -/
theorem normal_projection_residual_norm_sq_le (p : Point) (k : Frequency)
    (n : PhaseVector) (v : H p k)
    (orthogonal : inner ℝ (normalKineticInsert p k n - v) v = 0) :
    ‖normalKineticInsert p k n - v‖ ^ 2 ≤
      waveNumber k / p.1.density * ‖n‖ ^ 2 - ‖v‖ ^ 2 := by
  have bound := normalKineticInsert_norm_sq_le p k n
  have cross : inner ℝ (normalKineticInsert p k n) v = ‖v‖ ^ 2 := by
    simpa only [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] using orthogonal
  rw [norm_sub_sq_real, cross]
  linarith

end
end Navier.Semantics.FreeSurfaceModeKineticTrace
