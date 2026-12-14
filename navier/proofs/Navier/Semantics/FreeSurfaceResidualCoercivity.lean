import Navier.Semantics.FreeSurfacePrimitive

/-! A rational full-space lower bound for the clamped longitudinal strain form.

The curvature variable ranges over all interval L² classes. The boundary terms
are the actual primitive traces; no top boundary condition or finite test span
is imposed. The constants are the rational square completion of the free-surface residual form.
-/

namespace Navier.Semantics.FreeSurfaceResidualCoercivity

open FreeSurfaceVertical FreeSurfacePrimitive
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def lower : ℝ := 118 / 125

def curvatureEnergy (Q : ℝ) (c : L2) : ℝ :=
  ‖c + Q ^ 2 • K (K c)‖ ^ 2 + 4 * Q ^ 2 * ‖K c‖ ^ 2

def curvatureMap (Q : ℝ) : L2 →L[ℝ] L2 :=
  ContinuousLinearMap.id ℝ L2 + Q ^ 2 • K.comp K

def curvatureForm (Q : ℝ) (c d : L2) : ℝ :=
  inner ℝ (curvatureMap Q c) (curvatureMap Q d) + 4 * Q ^ 2 * inner ℝ (K c) (K d)

/-- The full-space Gram operator, built from the proved primitive adjoint. -/
def curvatureOperator (Q : ℝ) : L2 →L[ℝ] L2 :=
  curvatureMap Q + Q ^ 2 • Kstar.comp (Kstar.comp (curvatureMap Q)) +
    (4 * Q ^ 2) • Kstar.comp K

theorem curvatureMap_apply (Q : ℝ) (c : L2) :
    curvatureMap Q c = c + Q ^ 2 • K (K c) := rfl

theorem Kstar_inner (c d : L2) : inner ℝ (Kstar c) d = inner ℝ c (K d) := by
  rw [real_inner_comm, ← Kstar_adjoint, real_inner_comm]

theorem twice_Kstar_inner (c d : L2) :
    inner ℝ (Kstar (Kstar c)) d = inner ℝ c (K (K d)) := by
  rw [Kstar_inner, Kstar_inner]

theorem curvatureOperator_pairing (Q : ℝ) (c d : L2) :
    inner ℝ (curvatureOperator Q c) d = curvatureForm Q c d := by
  simp only [curvatureOperator, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    inner_add_left, real_inner_smul_left]
  rw [twice_Kstar_inner, Kstar_inner]
  simp only [curvatureForm, curvatureMap_apply, inner_add_right, inner_smul_right]

theorem curvatureForm_self (Q : ℝ) (c : L2) :
    curvatureForm Q c c = curvatureEnergy Q c := by
  simp only [curvatureForm, curvatureMap_apply, curvatureEnergy, real_inner_self_eq_norm_sq]

theorem curvatureOperator_self (Q : ℝ) (c : L2) :
    inner ℝ (curvatureOperator Q c) c = curvatureEnergy Q c := by
  rw [curvatureOperator_pairing, curvatureForm_self]

def completedCurvature (Q : ℝ) (c : L2) : L2 :=
  c + ((169 / 40 : ℝ) * Q ^ 2) • K (K c) - ((1329 / 200 : ℝ) * Q) • K c

def boundary (Q x y : ℝ) : ℝ :=
  Q * ((9303 / 25000 : ℝ) * x ^ 2 +
    2 * (3817 / 5000 : ℝ) * Q * x * y + (1572207 / 1000000 : ℝ) * Q ^ 2 * y ^ 2)

theorem lower_positive : 0 < lower := by norm_num [lower]

theorem boundary_square (Q x y : ℝ) :
    boundary Q x y =
      Q / (9303 / 25000 : ℝ) *
        ((9303 / 25000 : ℝ) * x + (3817 / 5000 : ℝ) * Q * y) ^ 2 +
      ((56752721 / 25000000000 : ℝ) / (9303 / 25000 : ℝ)) * Q ^ 3 * y ^ 2 := by
  unfold boundary
  ring

theorem boundary_nonnegative {Q : ℝ} (hQ : 0 ≤ Q) (x y : ℝ) : 0 ≤ boundary Q x y := by
  rw [boundary_square]
  positivity

theorem rational_square_completion (Q : ℝ) (c : L2) :
    curvatureEnergy Q c - lower * ‖c‖ ^ 2 =
      (7 / 125 : ℝ) * ‖completedCurvature Q c‖ ^ 2 +
      (2313 / 5000000 : ℝ) * Q ^ 2 * ‖K c‖ ^ 2 +
      (73 / 200000 : ℝ) * Q ^ 4 * ‖K (K c)‖ ^ 2 +
      boundary Q (trace c) (trace (K c)) := by
  have first : inner ℝ c (K c) = (trace c) ^ 2 / 2 := by
    nlinarith [primitive_inner_balance c c, real_inner_comm c (K c)]
  have second : inner ℝ (K (K c)) (K c) = (trace (K c)) ^ 2 / 2 := by
    nlinarith [primitive_inner_balance (K c) (K c), real_inner_comm (K c) (K (K c))]
  have mixed : inner ℝ c (K (K c)) = trace c * trace (K c) - ‖K c‖ ^ 2 := by
    have balance := primitive_inner_balance c (K c)
    rw [real_inner_self_eq_norm_sq] at balance
    linarith
  simp only [curvatureEnergy, completedCurvature, lower, boundary,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_left, real_inner_smul_left, inner_smul_right]
  rw [first, second, mixed]
  ring

/-- The lower bound covers the entire clamped form domain through its L² curvature. -/
theorem curvature_coercive {Q : ℝ} (hQ : 0 ≤ Q) (c : L2) :
    lower * ‖c‖ ^ 2 ≤ curvatureEnergy Q c := by
  have square := rational_square_completion Q c
  have bulk : 0 ≤ (7 / 125 : ℝ) * ‖completedCurvature Q c‖ ^ 2 +
      (2313 / 5000000 : ℝ) * Q ^ 2 * ‖K c‖ ^ 2 +
      (73 / 200000 : ℝ) * Q ^ 4 * ‖K (K c)‖ ^ 2 := by positivity
  have edge := boundary_nonnegative hQ (trace c) (trace (K c))
  linarith

theorem curvatureEnergy_nonnegative (Q : ℝ) (c : L2) : 0 ≤ curvatureEnergy Q c := by
  unfold curvatureEnergy
  positivity

theorem profile_energy (Q : ℝ) (p : Profile) :
    curvatureEnergy Q p.secondL2 =
      ‖p.secondL2 + Q ^ 2 • p.valueL2‖ ^ 2 + 4 * Q ^ 2 * ‖p.slopeL2‖ ^ 2 := by
  rw [curvatureEnergy, K_second, K_slope]

theorem profile_coercive {Q : ℝ} (hQ : 0 ≤ Q) (p : Profile) :
    lower * ‖p.secondL2‖ ^ 2 ≤
      ‖p.secondL2 + Q ^ 2 • p.valueL2‖ ^ 2 + 4 * Q ^ 2 * ‖p.slopeL2‖ ^ 2 := by
  simpa only [profile_energy] using curvature_coercive hQ p.secondL2

/-- The existing physical form at unit horizontal frequency has exactly this scale. -/
theorem physical_form_pairing (p : FreeSurfacePhysical.Parameters) (depth : 0 < p.depth)
    (c d : L2) :
    FreeSurfacePhysical.form p (ofSecond c) (ofSecond d) =
      (p.viscosity / p.depth ^ 3) * curvatureForm p.depth c d := by
  simp only [FreeSurfacePhysical.form, FreeSurfacePhysical.depthCurvature,
    ofSecond_slope, ofSecond_second, ofSecond_value, real_inner_smul_left,
    inner_smul_right, curvatureForm, curvatureMap_apply]
  field_simp [depth.ne']
  ring

theorem physical_form_ofSecond (p : FreeSurfacePhysical.Parameters) (depth : 0 < p.depth)
    (c : L2) :
    FreeSurfacePhysical.form p (ofSecond c) (ofSecond c) =
      (p.viscosity / p.depth ^ 3) * curvatureEnergy p.depth c := by
  rw [physical_form_pairing p depth, curvatureForm_self]

theorem physical_form_coercive (p : FreeSurfacePhysical.Parameters)
    (depth : 0 < p.depth) (viscosity : 0 < p.viscosity) (phi : Profile) :
    (p.viscosity / p.depth ^ 3) * lower * ‖phi.secondL2‖ ^ 2 ≤
      FreeSurfacePhysical.form p phi phi := by
  have same := equivalent_pairings p (show ProfileEquivalent (ofSecond phi.secondL2) phi from
    ofSecond_second phi.secondL2) phi
  have second := equivalent_pairings p (show ProfileEquivalent (ofSecond phi.secondL2) phi from
    ofSecond_second phi.secondL2) (ofSecond phi.secondL2)
  have symmetric (x y : Profile) : FreeSurfacePhysical.form p x y = FreeSurfacePhysical.form p y x := by
    simp only [FreeSurfacePhysical.form, real_inner_comm]
  have normalized : FreeSurfacePhysical.form p phi phi =
      FreeSurfacePhysical.form p (ofSecond phi.secondL2) (ofSecond phi.secondL2) := by
    rw [← same.2, symmetric, ← second.2]
  rw [normalized, physical_form_ofSecond p depth]
  have bound := mul_le_mul_of_nonneg_left (curvature_coercive depth.le phi.secondL2)
    (show 0 ≤ p.viscosity / p.depth ^ 3 by positivity)
  simpa only [mul_assoc] using bound

end
end Navier.Semantics.FreeSurfaceResidualCoercivity
