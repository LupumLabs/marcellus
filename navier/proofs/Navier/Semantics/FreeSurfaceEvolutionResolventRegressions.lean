import Navier.Semantics.FreeSurfaceEvolutionResolvent
import Navier.Semantics.FreeSurfaceSourceReconstruction
import Navier.Semantics.FreeSurfaceHilbertRegressions

/-! Actual dual equations, physical signs and unrestricted initial energy data. -/

namespace Navier.Semantics.FreeSurfaceEvolutionResolventRegressions

open FreeSurfacePhysical FreeSurfacePolynomial FreeSurfaceCellCertificate
open FreeSurfaceHilbert FreeSurfaceHilbertRegressions FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceSourceReconstruction FreeSurfaceEvolutionResolvent
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem zero_state_zero_load (p : Point) (h : ℝ) (positive : 0 < h) :
    resolvent p h positive 0 0 = 0 ∧ stateStep p h positive 0 0 = 0 := by
  have zero : resolventForm p h 0 = resolventLoad p h 0 0 := by
    simp only [map_zero, resolventLoad, smul_zero, add_zero]
  have solution := (resolvent_unique p h positive 0 0 0 zero).symm
  exact ⟨solution, by rw [stateStep, solution, map_zero]⟩

theorem arbitrary_initial_energy_outside_form_range (p : Point) (h : ℝ) (positive : 0 < h) :
    ∃ x : X p, (∀ w : W p, stateInclusion p w ≠ x) ∧
      stateStep p h positive x 0 ≠ x ∧
      ∃! w : W p, h⁻¹ • formPivot p w + coupledForm p w = h⁻¹ • pivot p x + momentumInsert p 0 := by
  have proper := stateInclusion_not_surjective p
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨x, outside⟩ := proper
  exact ⟨x, outside, outside _, resolvent_existsUnique p h positive x 0⟩

theorem physical_surface_equilibrium (p : Point) (eta : PhaseVector) :
    coupledForm p (encodeForm p 0 eta) = momentumInsert p (normalForceDual p (kappa p.1 • eta)) := by
  ext v
  simp only [coupledForm_apply, encodeForm_velocity, encodeForm_heightEnergy,
    inner_zero_left, map_zero, sub_zero, zero_add, momentumInsert_apply, energyNormalTrace_apply,
    real_inner_smul_left, inner_smul_right]
  change heightScale p * (heightScale p * inner ℝ eta (normalTrace p (inclusion p (formVelocity p v)))) =
    inner ℝ (kappa p.1 • eta) (normalTrace p (inclusion p (formVelocity p v)))
  rw [real_inner_smul_left, ← heightScale_sq p]
  ring

theorem physical_equilibrium_step (p : Point) (h : ℝ) (positive : 0 < h) (eta : PhaseVector) :
    resolvent p h positive (encodeState p 0 eta) (normalForceDual p (kappa p.1 • eta)) =
      encodeForm p 0 eta ∧
    stateStep p h positive (encodeState p 0 eta) (normalForceDual p (kappa p.1 • eta)) =
      encodeState p 0 eta := by
  have inclusion : stateInclusion p (encodeForm p 0 eta) = encodeState p 0 eta := by
    rw [stateInclusion_encodeForm, map_zero]
  have equation : resolventForm p h (encodeForm p 0 eta) =
      resolventLoad p h (encodeState p 0 eta) (normalForceDual p (kappa p.1 • eta)) := by
    change h⁻¹ • pivot p (stateInclusion p (encodeForm p 0 eta)) + coupledForm p (encodeForm p 0 eta) = _
    rw [inclusion, physical_surface_equilibrium]
    rfl
  have solution := (resolvent_unique p h positive _ _ _ equation).symm
  exact ⟨solution, by rw [stateStep, solution, inclusion]⟩

def signedHeight : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), -1]

private theorem signedHeight_norm_sq : ‖signedHeight‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num [signedHeight]

theorem signed_joint_physical_load_is_nonzero (p : Point) :
    normalForceDual p (kappa p.1 • signedHeight) ≠ 0 ∧
      normalForceDual p (kappa p.1 • signedHeight) (chartLift p .Cubic signedHeight) =
        2 * kappa p.1 * (beta (Navier.FreeSurface.Meaning.semanticWords .Cubic) : ℝ) := by
  have evaluation : normalForceDual p (kappa p.1 • signedHeight) (chartLift p .Cubic signedHeight) =
      2 * kappa p.1 * (beta (Navier.FreeSurface.Meaning.semanticWords .Cubic) : ℝ) := by
    change inner ℝ (kappa p.1 • signedHeight)
      (normalTrace p (inclusion p (chartLift p .Cubic signedHeight))) = _
    rw [chartLift_normalTrace, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, signedHeight_norm_sq]
    ring
  refine ⟨?_, evaluation⟩
  intro zero
  rw [zero, zero_apply] at evaluation
  have betaPositive : (0 : ℝ) < beta (Navier.FreeSurface.Meaning.semanticWords .Cubic) := by
    norm_num [Navier.FreeSurface.Meaning.semanticWords, cubic_beta]
  have positive : 0 < 2 * kappa p.1 * (beta (Navier.FreeSurface.Meaning.semanticWords .Cubic) : ℝ) :=
    mul_pos (mul_pos (by norm_num) (kappa_pos p)) betaPositive
  exact positive.ne' evaluation.symm

theorem nominal_signed_stationary_state (h : ℝ) (positive : 0 < h) :
    physicalHeight nominalPoint
      (stateStep nominalPoint h positive (encodeState nominalPoint 0 signedHeight)
        (normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))) = signedHeight ∧
    ‖stateStep nominalPoint h positive (encodeState nominalPoint 0 signedHeight)
      (normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))‖ ^ 2 = 4 := by
  rw [(physical_equilibrium_step nominalPoint h positive signedHeight).2,
    encodeState_physicalHeight, encodeState_norm_sq, norm_zero, signedHeight_norm_sq]
  norm_num [nominalPoint, kappa]

theorem positive_step_exact_half_load_coefficient (p : Point) (x : X p) (f : StrongDual ℝ (V p)) :
    ‖stateStep p 2 (by norm_num) x f‖ ^ 2 +
      ‖stateStep p 2 (by norm_num) x f - x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖f‖ ^ 2 := by
  have bound := discrete_energy_bound p (h := 2) (by norm_num) x f _
    (resolvent_spec p 2 (by norm_num) x f)
  norm_num [stateStep] at bound ⊢
  exact bound

theorem same_load_difference_contracts (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f : StrongDual ℝ (V p)) :
    ‖stateStep p h positive x f - stateStep p h positive y f‖ ≤ ‖x - y‖ :=
  stateStep_same_load_contraction p h positive x y f

theorem nonpositive_step_has_no_coercivity (p : Point) {h : ℝ} (nonpositive : h ≤ 0) :
    ¬IsCoercive (resolventForm p h) := by
  let z : PhaseVector := WithLp.toLp 2 ![1, 0]
  have formSize : ‖energyForm p 0 z‖ ^ 2 = 1 := by
    rw [form_norm_sq, formVelocity_energyForm, formHeightEnergy_energyForm]
    rw [norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [z]
  have stateSize : ‖stateInclusion p (energyForm p 0 z)‖ ^ 2 = 1 := by
    rw [state_norm_sq, stateInclusion_velocity, stateInclusion_heightEnergy,
      formVelocity_energyForm, formHeightEnergy_energyForm, map_zero]
    rw [norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [z]
  rintro ⟨alpha, positive, lower⟩
  have tested := lower (energyForm p 0 z)
  rw [resolventForm_apply, real_inner_self_eq_norm_sq, stateSize,
    mul_one, surface_only_form_self, add_zero] at tested
  have inverse : h⁻¹ ≤ 0 := inv_nonpos.mpr nonpositive
  nlinarith

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (h : ℝ),
    W p →L[ℝ] StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm

example : ∀ (p : Point) (h : ℝ) (x : X p) (f : StrongDual ℝ (V p)),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventLoad

example : ∀ (p : Point) (h : ℝ) (w v : W p),
    resolventForm p h w v = h⁻¹ * inner ℝ (stateInclusion p w) (stateInclusion p v) + coupledForm p w v :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm_apply

example : ∀ (p : Point) (h : ℝ) (x : X p) (f : StrongDual ℝ (V p)) (w : W p),
    resolventLoad p h x f w = h⁻¹ * inner ℝ x (stateInclusion p w) + f (formVelocity p w) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventLoad_apply

example : ∀ (p : Point) {h : ℝ} (positive : 0 < h),
    IsCoercive (resolventForm p h) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm_isCoercive

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h),
    W p ≃L[ℝ] StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventEquiv

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (w : W p),
    resolventEquiv p h positive w = resolventForm p h w :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventEquiv_apply

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)),
    W p :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)),
    resolventForm p h (resolvent p h positive x f) = resolventLoad p h x f :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_spec

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p))
    (w : W p) (equation : resolventForm p h w = resolventLoad p h x f),
    w = resolvent p h positive x f :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_unique

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)),
    ∃! w : W p, h⁻¹ • formPivot p w + coupledForm p w = h⁻¹ • pivot p x + momentumInsert p f :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_existsUnique

example : ∀ (p : Point) {h : ℝ} (positive : 0 < h)
    (x : X p) (f : StrongDual ℝ (V p)) (w : W p)
    (equation : resolventForm p h w = resolventLoad p h x f),
    ‖stateInclusion p w‖ ^ 2 - ‖x‖ ^ 2 + ‖stateInclusion p w - x‖ ^ 2 +
      2 * h * ‖formVelocity p w‖ ^ 2 = 2 * h * f (formVelocity p w) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.discrete_energy_identity

example : ∀ (p : Point) {h : ℝ} (positive : 0 < h)
    (x : X p) (f : StrongDual ℝ (V p)) (w : W p)
    (equation : resolventForm p h w = resolventLoad p h x f),
    ‖stateInclusion p w‖ ^ 2 + ‖stateInclusion p w - x‖ ^ 2 ≤ ‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.discrete_energy_bound

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)),
    X p :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (x : X p) (f : StrongDual ℝ (V p)),
    ‖stateStep p h positive x f‖ ≤ Real.sqrt (‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_norm_bound

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f g : StrongDual ℝ (V p)),
    resolvent p h positive (x - y) (f - g) = resolvent p h positive x f - resolvent p h positive y g :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_sub

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f g : StrongDual ℝ (V p)),
    ‖stateStep p h positive x f - stateStep p h positive y g‖ ^ 2 +
      ‖(stateStep p h positive x f - stateStep p h positive y g) - (x - y)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 + h / 2 * ‖f - g‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_comparison

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f : StrongDual ℝ (V p)),
    ‖stateStep p h positive x f - stateStep p h positive y f‖ ≤ ‖x - y‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_same_load_contraction

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h),
    resolvent p h positive 0 0 = 0 ∧ stateStep p h positive 0 0 = 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.zero_state_zero_load

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h),
    ∃ x : X p, (∀ w : W p, stateInclusion p w ≠ x) ∧
      stateStep p h positive x 0 ≠ x ∧
      ∃! w : W p, h⁻¹ • formPivot p w + coupledForm p w = h⁻¹ • pivot p x + momentumInsert p 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.arbitrary_initial_energy_outside_form_range

example : ∀ (p : Point) (eta : PhaseVector),
    coupledForm p (encodeForm p 0 eta) = momentumInsert p (normalForceDual p (kappa p.1 • eta)) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.physical_surface_equilibrium

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h) (eta : PhaseVector),
    resolvent p h positive (encodeState p 0 eta) (normalForceDual p (kappa p.1 • eta)) =
      encodeForm p 0 eta ∧
    stateStep p h positive (encodeState p 0 eta) (normalForceDual p (kappa p.1 • eta)) =
      encodeState p 0 eta :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.physical_equilibrium_step

example : PhaseVector :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight

example : ∀ (p : Point),
    normalForceDual p (kappa p.1 • signedHeight) ≠ 0 ∧
      normalForceDual p (kappa p.1 • signedHeight) (chartLift p .Cubic signedHeight) =
        2 * kappa p.1 * (beta (Navier.FreeSurface.Meaning.semanticWords .Cubic) : ℝ) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signed_joint_physical_load_is_nonzero

example : ∀ (h : ℝ) (positive : 0 < h),
    physicalHeight nominalPoint
      (stateStep nominalPoint h positive (encodeState nominalPoint 0 signedHeight)
        (normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))) = signedHeight ∧
    ‖stateStep nominalPoint h positive (encodeState nominalPoint 0 signedHeight)
      (normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))‖ ^ 2 = 4 :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.nominal_signed_stationary_state

example : ∀ (p : Point) (x : X p) (f : StrongDual ℝ (V p)),
    ‖stateStep p 2 (by norm_num) x f‖ ^ 2 +
      ‖stateStep p 2 (by norm_num) x f - x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖f‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.positive_step_exact_half_load_coefficient

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h)
    (x y : X p) (f : StrongDual ℝ (V p)),
    ‖stateStep p h positive x f - stateStep p h positive y f‖ ≤ ‖x - y‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.same_load_difference_contracts

example : ∀ (p : Point) {h : ℝ} (nonpositive : h ≤ 0),
    ¬IsCoercive (resolventForm p h) :=
  @Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.nonpositive_step_has_no_coercivity

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceEvolutionResolventRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventLoad

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm_apply

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm_isCoercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventForm_isCoercive

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventEquiv

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolventEquiv_apply

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_spec

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_unique

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_existsUnique

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.discrete_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.discrete_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.discrete_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.discrete_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_norm_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.resolvent_sub

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_comparison

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_same_load_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolvent.stateStep_same_load_contraction

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.zero_state_zero_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.zero_state_zero_load

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.arbitrary_initial_energy_outside_form_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.arbitrary_initial_energy_outside_form_range

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.physical_surface_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.physical_surface_equilibrium

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.physical_equilibrium_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.physical_equilibrium_step

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signedHeight

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signed_joint_physical_load_is_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.signed_joint_physical_load_is_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.nominal_signed_stationary_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.nominal_signed_stationary_state

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.positive_step_exact_half_load_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.positive_step_exact_half_load_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.same_load_difference_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.same_load_difference_contracts

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.nonpositive_step_has_no_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionResolventRegressions.nonpositive_step_has_no_coercivity
