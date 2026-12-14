import Navier.Semantics.FreeSurfaceModeStateSpace
import Navier.Semantics.FreeSurfaceImplicitHilbertStep
import Navier.Semantics.FreeSurfaceEvolutionResolvent

/-! A positive implicit step on the concrete nonzero modal carriers. -/

namespace Navier.Semantics.FreeSurfaceModeResolvent

open FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem shifted (p : Point) (k : Frequency) (w : W p k) :
    ‖w‖ ^ 2 ≤ ‖formVelocity p k w‖ ^ 2 + ‖stateInclusion p k w‖ ^ 2 := by
  simpa only [shiftedForm_self] using shiftedForm_coercive p k w

private theorem generic_pivot (p : Point) (k : Frequency) :
    FreeSurfaceImplicitHilbertStep.pivot (stateInclusion p k) = pivot p k := by
  ext x w
  rw [FreeSurfaceImplicitHilbertStep.pivot_apply, pivot_apply]

private theorem equation_iff (p : Point) (k : Frequency) (h : ℝ)
    (x : X p k) (f : StrongDual ℝ (V p k)) (w : W p k) :
    FreeSurfaceImplicitHilbertStep.resolventForm (stateInclusion p k) (coupledForm p k) h w =
      FreeSurfaceImplicitHilbertStep.resolventLoad (stateInclusion p k) (formVelocity p k) h x f ↔
    h⁻¹ • pivot p k (stateInclusion p k w) + coupledForm p k w =
      h⁻¹ • pivot p k x + momentumInsert p k f := by
  rw [FreeSurfaceImplicitHilbertStep.resolventForm, FreeSurfaceImplicitHilbertStep.resolventLoad,
    FreeSurfaceImplicitHilbertStep.gram, generic_pivot]
  rfl

def resolvent (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) : W p k :=
  FreeSurfaceImplicitHilbertStep.resolvent (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x f

def stateStep (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) : X p k :=
  stateInclusion p k (resolvent p k h positive x f)

theorem resolvent_spec (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    h⁻¹ • pivot p k (stateStep p k h positive x f) + coupledForm p k (resolvent p k h positive x f) =
      h⁻¹ • pivot p k x + momentumInsert p k f :=
  (equation_iff p k h x f _).1
    (FreeSurfaceImplicitHilbertStep.resolvent_spec (stateInclusion p k) (formVelocity p k)
      (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x f)

theorem resolvent_weak (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) (test : W p k) :
    h⁻¹ * inner ℝ (stateStep p k h positive x f - x) (stateInclusion p k test) +
      coupledForm p k (resolvent p k h positive x f) test = f (formVelocity p k test) := by
  have tested := congrArg (fun ell : StrongDual ℝ (W p k) => ell test)
    (resolvent_spec p k h positive x f)
  simp only [add_apply, smul_apply, smul_eq_mul,
    pivot_apply, momentumInsert_apply] at tested
  rw [inner_sub_left]
  nlinarith [tested]

theorem resolvent_unique (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) (w : W p k)
    (equation : h⁻¹ • pivot p k (stateInclusion p k w) + coupledForm p k w =
      h⁻¹ • pivot p k x + momentumInsert p k f) :
    w = resolvent p k h positive x f :=
  FreeSurfaceImplicitHilbertStep.resolvent_unique (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x f w
    ((equation_iff p k h x f w).2 equation)

theorem resolvent_existsUnique (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    ∃! w : W p k, h⁻¹ • pivot p k (stateInclusion p k w) + coupledForm p k w =
      h⁻¹ • pivot p k x + momentumInsert p k f :=
  ⟨resolvent p k h positive x f, resolvent_spec p k h positive x f,
    fun w equation => resolvent_unique p k h positive x f w equation⟩

theorem discrete_energy_identity (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    ‖stateStep p k h positive x f‖ ^ 2 - ‖x‖ ^ 2 + ‖stateStep p k h positive x f - x‖ ^ 2 +
      2 * h * ‖formVelocity p k (resolvent p k h positive x f)‖ ^ 2 =
        2 * h * f (formVelocity p k (resolvent p k h positive x f)) :=
  FreeSurfaceImplicitHilbertStep.discrete_energy_identity (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) positive x f _
    (FreeSurfaceImplicitHilbertStep.resolvent_spec (stateInclusion p k) (formVelocity p k)
      (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x f)

theorem discrete_energy_bound (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    ‖stateStep p k h positive x f‖ ^ 2 + ‖stateStep p k h positive x f - x‖ ^ 2 ≤
      ‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2 :=
  FreeSurfaceImplicitHilbertStep.discrete_energy_bound (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) positive x f _
    (FreeSurfaceImplicitHilbertStep.resolvent_spec (stateInclusion p k) (formVelocity p k)
      (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x f)

theorem stateStep_norm_bound (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    ‖stateStep p k h positive x f‖ ≤ Real.sqrt (‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2) :=
  FreeSurfaceImplicitHilbertStep.stateStep_norm_bound (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x f

theorem resolvent_sub (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) (f g : StrongDual ℝ (V p k)) :
    resolvent p k h positive (x - y) (f - g) =
      resolvent p k h positive x f - resolvent p k h positive y g :=
  FreeSurfaceImplicitHilbertStep.resolvent_sub (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x y f g

theorem stateStep_comparison (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) (f g : StrongDual ℝ (V p k)) :
    ‖stateStep p k h positive x f - stateStep p k h positive y g‖ ^ 2 +
      ‖(stateStep p k h positive x f - stateStep p k h positive y g) - (x - y)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 + h / 2 * ‖f - g‖ ^ 2 :=
  FreeSurfaceImplicitHilbertStep.stateStep_comparison (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x y f g

theorem stateStep_same_load_contraction (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) (f : StrongDual ℝ (V p k)) :
    ‖stateStep p k h positive x f - stateStep p k h positive y f‖ ≤ ‖x - y‖ :=
  FreeSurfaceImplicitHilbertStep.stateStep_same_load_contraction (stateInclusion p k) (formVelocity p k)
    (coupledForm p k) (coupledForm_self p k) (shifted p k) h positive x y f

theorem resolvent_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (h : ℝ) (positive : 0 < h) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    formStateUnit p k unit (resolvent (FreeSurfaceHilbert.toPositivePoint p) k h positive x (unitLoadPullback p k unit f)) =
      FreeSurfaceEvolutionResolvent.resolvent p h positive (stateUnit p k unit x) f := by
  apply FreeSurfaceEvolutionResolvent.resolvent_unique
  ext test
  obtain ⟨v, rfl⟩ := (formStateUnit p k unit).surjective test
  rw [FreeSurfaceEvolutionResolvent.resolventForm_apply,
    FreeSurfaceEvolutionResolvent.resolventLoad_apply,
    ← stateInclusion_unit p k unit, ← stateInclusion_unit p k unit,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    coupledForm_unit_eval, formStateUnit_velocity]
  have tested := congrArg (fun ell : StrongDual ℝ (W (FreeSurfaceHilbert.toPositivePoint p) k) => ell v)
    (resolvent_spec (FreeSurfaceHilbert.toPositivePoint p) k h positive x (unitLoadPullback p k unit f))
  simpa only [add_apply, smul_apply, smul_eq_mul,
    pivot_apply, momentumInsert_apply, unitLoadPullback_apply, stateStep] using tested

theorem stateStep_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (h : ℝ) (positive : 0 < h) (x : X (FreeSurfaceHilbert.toPositivePoint p) k) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    stateUnit p k unit (stateStep (FreeSurfaceHilbert.toPositivePoint p) k h positive x (unitLoadPullback p k unit f)) =
      FreeSurfaceEvolutionResolvent.stateStep p h positive (stateUnit p k unit x) f := by
  rw [stateStep, stateInclusion_unit, resolvent_unit]
  rfl

end
end Navier.Semantics.FreeSurfaceModeResolvent
