import Navier.Semantics.FreeSurfaceTimeRegularization
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Positive implicit steps on the actual physical state/form triple. -/

namespace Navier.Semantics.FreeSurfaceEvolutionResolvent

open FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def resolventForm (p : Point) (h : ℝ) : W p →L[ℝ] StrongDual ℝ (W p) :=
  h⁻¹ • formPivot p + coupledForm p

def resolventLoad (p : Point) (h : ℝ) (x : X p) (f : StrongDual ℝ (V p)) : StrongDual ℝ (W p) :=
  h⁻¹ • pivot p x + momentumInsert p f

theorem resolventForm_apply (p : Point) (h : ℝ) (w v : W p) :
    resolventForm p h w v = h⁻¹ * inner ℝ (stateInclusion p w) (stateInclusion p v) + coupledForm p w v := by
  simp only [resolventForm, add_apply, smul_apply,
    smul_eq_mul, formPivot, ContinuousLinearMap.comp_apply, pivot_apply]

theorem resolventLoad_apply (p : Point) (h : ℝ) (x : X p) (f : StrongDual ℝ (V p)) (w : W p) :
    resolventLoad p h x f w = h⁻¹ * inner ℝ x (stateInclusion p w) + f (formVelocity p w) := by
  simp only [resolventLoad, add_apply, smul_apply,
    smul_eq_mul, pivot_apply, momentumInsert_apply]

theorem resolventForm_isCoercive (p : Point) {h : ℝ} (positive : 0 < h) :
    IsCoercive (resolventForm p h) := by
  have coefficient : 0 < min (1 : ℝ) h⁻¹ := lt_min zero_lt_one (inv_pos.mpr positive)
  refine ⟨min 1 h⁻¹, coefficient, fun w => ?_⟩
  rw [resolventForm_apply, coupledForm_self, real_inner_self_eq_norm_sq]
  have shifted := shiftedForm_coercive p w
  rw [shiftedForm_self] at shifted
  have lower := mul_le_mul_of_nonneg_left shifted coefficient.le
  have viscous := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) h⁻¹)
    (sq_nonneg ‖formVelocity p w‖)
  have mass := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) h⁻¹)
    (sq_nonneg ‖stateInclusion p w‖)
  nlinarith

def resolventEquiv (p : Point) (h : ℝ) (positive : 0 < h) : W p ≃L[ℝ] StrongDual ℝ (W p) :=
  (resolventForm_isCoercive p positive).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (W p)).toContinuousLinearEquiv

theorem resolventEquiv_apply (p : Point) (h : ℝ) (positive : 0 < h) (w : W p) :
    resolventEquiv p h positive w = resolventForm p h w := by
  ext v
  exact (resolventForm_isCoercive p positive).continuousLinearEquivOfBilin_apply w v

def resolvent (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)) : W p :=
  (resolventEquiv p h positive).symm (resolventLoad p h x f)

theorem resolvent_spec (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)) :
    resolventForm p h (resolvent p h positive x f) = resolventLoad p h x f := by
  rw [← resolventEquiv_apply p h positive]
  exact (resolventEquiv p h positive).apply_symm_apply _

theorem resolvent_unique (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p))
    (w : W p) (equation : resolventForm p h w = resolventLoad p h x f) :
    w = resolvent p h positive x f := by
  apply (resolventEquiv p h positive).injective
  rw [resolventEquiv_apply, resolventEquiv_apply, equation, resolvent_spec]

theorem resolvent_existsUnique (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)) :
    ∃! w : W p, h⁻¹ • formPivot p w + coupledForm p w = h⁻¹ • pivot p x + momentumInsert p f :=
  ⟨resolvent p h positive x f, resolvent_spec p h positive x f,
    fun w equation => resolvent_unique p h positive x f w equation⟩

theorem discrete_energy_identity (p : Point) {h : ℝ} (positive : 0 < h)
    (x : X p) (f : StrongDual ℝ (V p)) (w : W p)
    (equation : resolventForm p h w = resolventLoad p h x f) :
    ‖stateInclusion p w‖ ^ 2 - ‖x‖ ^ 2 + ‖stateInclusion p w - x‖ ^ 2 +
      2 * h * ‖formVelocity p w‖ ^ 2 = 2 * h * f (formVelocity p w) := by
  have tested := congrArg (fun ell : StrongDual ℝ (W p) => ell w) equation
  rw [resolventForm_apply, resolventLoad_apply, coupledForm_self, real_inner_self_eq_norm_sq] at tested
  have scaled := congrArg (fun value : ℝ => h * value) tested
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul] at scaled
  rw [norm_sub_sq_real]
  nlinarith [scaled, real_inner_comm x (stateInclusion p w)]

theorem discrete_energy_bound (p : Point) {h : ℝ} (positive : 0 < h)
    (x : X p) (f : StrongDual ℝ (V p)) (w : W p)
    (equation : resolventForm p h w = resolventLoad p h x f) :
    ‖stateInclusion p w‖ ^ 2 + ‖stateInclusion p w - x‖ ^ 2 ≤ ‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2 := by
  have action : f (formVelocity p w) ≤ ‖f‖ * ‖formVelocity p w‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.le_opNorm (formVelocity p w))
  have square : f (formVelocity p w) - ‖formVelocity p w‖ ^ 2 ≤ ‖f‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖formVelocity p w‖ - ‖f‖ / 2)]
  have scaled := mul_le_mul_of_nonneg_left square (show 0 ≤ 2 * h by positivity)
  have energy := discrete_energy_identity p positive x f w equation
  nlinarith

def stateStep (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)) : X p :=
  stateInclusion p (resolvent p h positive x f)

theorem stateStep_norm_bound (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)) :
    ‖stateStep p h positive x f‖ ≤ Real.sqrt (‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2) := by
  have energy := discrete_energy_bound p positive x f _ (resolvent_spec p h positive x f)
  exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans energy)

theorem resolvent_sub (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f g : StrongDual ℝ (V p)) :
    resolvent p h positive (x - y) (f - g) = resolvent p h positive x f - resolvent p h positive y g := by
  symm
  apply resolvent_unique p h positive (x - y) (f - g)
  rw [map_sub, resolvent_spec, resolvent_spec]
  simp only [resolventLoad, map_sub, smul_sub]
  abel

theorem stateStep_comparison (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f g : StrongDual ℝ (V p)) :
    ‖stateStep p h positive x f - stateStep p h positive y g‖ ^ 2 +
      ‖(stateStep p h positive x f - stateStep p h positive y g) - (x - y)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 + h / 2 * ‖f - g‖ ^ 2 := by
  have energy := discrete_energy_bound p positive (x - y) (f - g) _
    (resolvent_spec p h positive (x - y) (f - g))
  rw [resolvent_sub, map_sub] at energy
  exact energy

theorem stateStep_same_load_contraction (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f : StrongDual ℝ (V p)) :
    ‖stateStep p h positive x f - stateStep p h positive y f‖ ≤ ‖x - y‖ := by
  have comparison := stateStep_comparison p h positive x y f f
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at comparison
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    ((le_add_of_nonneg_right (sq_nonneg _)).trans comparison)

end
end Navier.Semantics.FreeSurfaceEvolutionResolvent
