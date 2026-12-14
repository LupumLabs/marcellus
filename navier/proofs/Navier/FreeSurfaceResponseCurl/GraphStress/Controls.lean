import Navier.FreeSurfaceResponseCurl.GraphStress.Law

/-! Local controls for orientation, the horizontal stress block, and mixed
capillary curvature. These compare tractions at one horizontal location. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Matrix
open scoped Matrix BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem invSqrt_nineSixteenths : invSqrt (9 / 16) = 4 / 5 := by
  unfold invSqrt
  rw [show (1 : ℝ) + 9 / 16 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- An optical vertical normal does not determine the projection of fixed
Cartesian wind into the mechanical normal direction. -/
theorem equal_vertical_normal_distinct_wind_force :
    let sx : Fin 2 → ℝ := ![3 / 4, 0]
    let sy : Fin 2 → ℝ := ![0, 3 / 4]
    let wind : Vector := ![1, 0, 0]
    slopeSquare sx = 9 / 16 ∧ slopeSquare sy = 9 / 16 ∧
      unitNormal sx 2 = 4 / 5 ∧ unitNormal sy 2 = 4 / 5 ∧
      unitNormal sx ⬝ᵥ wind = -(3 / 5) ∧ unitNormal sy ⬝ᵥ wind = 0 := by
  dsimp only
  have sx : slopeSquare ![3 / 4, 0] = 9 / 16 := by
    norm_num [slopeSquare, Matrix.cons_val_one]
  have sy : slopeSquare ![0, 3 / 4] = 9 / 16 := by
    norm_num [slopeSquare, Matrix.cons_val_one]
  norm_num [sx, sy, unitNormal, graphNormal, invSqrt_nineSixteenths, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul]

/-- The horizontal shear leaves the complete flat traction unchanged. On the
sloping graph it gives a transverse tangent component, and the matched flat
Cartesian wind still leaves a nonzero signed normal residual. -/
theorem hidden_horizontal_shear :
    let s : Fin 2 → ℝ := ![-(3 / 4), 0]
    let B : Stress := !![0, 1 / 2, -1 / 4; 1 / 2, 0, 0; -1 / 4, 0, 0]
    let reduced : Stress := !![0, 0, -1 / 4; 0, 0, 0; -1 / 4, 0, 0]
    let wind : Vector := ![-1 / 4, 0, 0]
    let n := unitNormal s
    let force := physicalResidual s 0 B 0 0 wind
    flatNormalResidual 0 B 0 0 wind = 0 ∧
      flatRotatedTangentResidual B wind = 0 ∧
      B.mulVec verticalUnit = reduced.mulVec verticalUnit ∧
      n ⬝ᵥ force = -(9 / 100) ∧
      tangentProjection n force 1 = 3 / 10 ∧
      tangentProjection n (physicalResidual s 0 reduced 0 0 wind) 1 = 0 := by
  dsimp only
  have sq : slopeSquare ![-(3 / 4), 0] = 9 / 16 := by
    norm_num [slopeSquare, Matrix.cons_val_one]
  have n : unitNormal ![-(3 / 4), 0] = ![3 / 5, 0, 4 / 5] := by
    funext i
    rw [unitNormal_apply, sq, invSqrt_nineSixteenths]
    fin_cases i <;> norm_num [graphNormal, Matrix.cons_val_one, Matrix.cons_val_two]
  have traction : (!![0, 1 / 2, -1 / 4; 1 / 2, 0, 0; -1 / 4, 0, 0] : Stress).mulVec verticalUnit =
      ![-1 / 4, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [verticalUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 => rw [flatRotatedTangentResidual, traction, sub_self, map_zero]
  all_goals first | (funext i; fin_cases i) | skip
  all_goals try simp only [physicalResidual, tangentProjection, n]
  all_goals norm_num [flatNormalResidual, verticalUnit, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_one,
    Matrix.cons_val_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals norm_num [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two]

/-- With zero Laplacian, the mixed Hessian alone determines the restoring
curvature. Reversing the crosswind slope reverses its sign. -/
theorem mixed_hessian_curvature_sign :
    let H : HeightHessian := !![0, 1; 1, 0]
    laplacian H = 0 ∧
      curvatureNumerator ![3 / 5, 4 / 5] H = -(24 / 25) ∧
      curvatureNumerator ![3 / 5, -4 / 5] H = 24 / 25 := by
  dsimp only
  norm_num [laplacian, curvatureNumerator_components, Matrix.cons_val_one]

end
end Navier.FreeSurfaceResponseCurl.GraphStress
