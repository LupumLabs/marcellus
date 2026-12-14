import Navier.HangingFaceFlux.RepairContract.RectangularSweep

/-! Arithmetic bounds for the lift and reflection constants. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep

theorem divergence_constant_lt : 27 * Real.sqrt 6 + 6 * Real.sqrt 2 < 75 := by
  have hsix : Real.sqrt 6 < 49 / 20 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have htwo : Real.sqrt 2 < 99 / 70 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith only [hsix, htwo]

theorem partial_constant_le : (2 * (102 + 2 * 16 * 103) : ℝ) ≤ 6800 := by
  norm_num

/-- Rounded square-lift factors give a uniform numerical bound on the template's
reflection factor, provided those factors realize the physical lifts. -/
theorem patch_constant_lt : patchConstant (localConstant 75 6800) < 7 * 10 ^ 28 := by
  have hnonneg : 0 ≤ patchConstant (localConstant 75 6800) :=
    mul_nonneg (by norm_num [localConstant]) (Real.sqrt_nonneg _)
  apply (sq_lt_sq₀ hnonneg (by positivity)).mp
  rw [patchConstant, mul_pow, Real.sq_sqrt (patchFactor_nonneg _)]
  norm_num [localConstant, patchFactor, alpha, beta]

end Navier.HangingFaceFlux.RepairContract.RectangularSweep
