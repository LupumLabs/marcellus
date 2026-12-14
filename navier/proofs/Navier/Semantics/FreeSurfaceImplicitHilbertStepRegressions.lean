import Navier.Semantics.FreeSurfaceImplicitHilbertStep
import Navier.Semantics.FreeSurfaceEvolutionResolventRegressions

/-! Noncontractive maps, skew energy, sharp forcing and arbitrary mass data. -/

namespace Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions

open FreeSurfaceImplicitHilbertStep FreeSurfaceHilbert FreeSurfaceCellCertificate
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def scalarIdentity : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
def doubleInclusion : ℝ →L[ℝ] ℝ := (2 : ℝ) • scalarIdentity
def scalarDissipation : ℝ →L[ℝ] StrongDual ℝ ℝ :=
  (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem scalar_self (w : ℝ) : scalarDissipation w w = ‖scalarIdentity w‖ ^ 2 := by
  exact real_inner_self_eq_norm_sq w

private theorem scalar_shifted (I : ℝ →L[ℝ] ℝ) (w : ℝ) :
    ‖w‖ ^ 2 ≤ ‖scalarIdentity w‖ ^ 2 + ‖I w‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

private theorem scalar_solution (x load : ℝ) :
    resolvent scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) 1 (by norm_num) x (scalarDissipation load) = (x + load) / 2 := by
  symm
  apply resolvent_unique scalarIdentity scalarIdentity scalarDissipation scalar_self
    (scalar_shifted scalarIdentity) 1 (by norm_num) x (scalarDissipation load)
  apply ContinuousLinearMap.ext
  intro v
  rw [resolventForm_apply, resolventLoad_apply]
  change (1 : ℝ)⁻¹ * inner ℝ ((x + load) / 2) v + inner ℝ ((x + load) / 2) v =
    (1 : ℝ)⁻¹ * inner ℝ x v + inner ℝ load v
  simp only [Real.inner_apply, inv_one]
  ring

theorem noncontractive_inclusion_actual_step :
    ‖doubleInclusion 1‖ > ‖(1 : ℝ)‖ ∧
      resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 = 2 / 5 ∧
      stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 = 4 / 5 ∧
      ‖stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0‖ ^ 2 +
        ‖stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
          (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 - 1‖ ^ 2 +
        2 * ‖resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
          (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0‖ ^ 2 = 1 := by
  have equation : resolventForm doubleInclusion scalarDissipation 1 (2 / 5) =
      resolventLoad doubleInclusion scalarIdentity 1 1 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [resolventForm_apply, resolventLoad_apply]
    change (1 : ℝ)⁻¹ * inner ℝ (2 * (2 / 5)) (2 * v) + inner ℝ (2 / 5) v =
      (1 : ℝ)⁻¹ * inner ℝ 1 (2 * v) + 0
    simp only [Real.inner_apply, inv_one]
    ring
  have solved := (resolvent_unique doubleInclusion scalarIdentity scalarDissipation scalar_self
    (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 (2 / 5) equation).symm
  have state : stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 = 4 / 5 := by
    rw [stateStep, solved]
    norm_num [doubleInclusion, scalarIdentity]
  refine ⟨by norm_num [doubleInclusion, scalarIdentity], solved, state, ?_⟩
  rw [state, solved]
  norm_num

theorem different_loads_sharp_half_coefficient :
    let f := scalarDissipation 1
    let g := scalarDissipation (-1)
    stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) 1 (by norm_num) 0 f = 1 / 2 ∧
      stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) 1 (by norm_num) 0 g = -1 / 2 ∧
      ‖stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 f -
        stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 g‖ ^ 2 +
        ‖stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 f -
        stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 g‖ ^ 2 = (1 / 2 : ℝ) * ‖f - g‖ ^ 2 ∧
      0 < ‖f - g‖ ^ 2 := by
  dsimp only
  have first : stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) 1 (by norm_num) 0 (scalarDissipation 1) = 1 / 2 := by
    rw [stateStep, scalar_solution]
    norm_num [scalarIdentity]
  have second : stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) 1 (by norm_num) 0 (scalarDissipation (-1)) = -1 / 2 := by
    rw [stateStep, scalar_solution]
    norm_num [scalarIdentity]
  have loadNorm : ‖scalarDissipation 1 - scalarDissipation (-1)‖ ^ 2 = 4 := by
    rw [← map_sub]
    change ‖InnerProductSpace.toDual ℝ ℝ ((1 : ℝ) - -1)‖ ^ 2 = 4
    rw [LinearIsometryEquiv.norm_map]
    norm_num
  refine ⟨first, second, ?_, ?_⟩
  · rw [first, second, loadNorm]
    norm_num
  · rw [loadNorm]
    norm_num

def planeRotation : PhaseVector →L[ℝ] PhaseVector :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1,
      PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0])

def planeForm : PhaseVector →L[ℝ] StrongDual ℝ PhaseVector :=
  (InnerProductSpace.toDual ℝ PhaseVector).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ PhaseVector + planeRotation)

private theorem planeForm_apply (x y : PhaseVector) :
    planeForm x y = inner ℝ x y + inner ℝ (planeRotation x) y := by
  change inner ℝ (x + planeRotation x) y = _
  exact inner_add_left _ _ _

private theorem planeRotation_self (x : PhaseVector) : inner ℝ (planeRotation x) x = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℝ (-x 1) (x 0) + inner ℝ (x 0) (x 1) = 0
  simp only [Real.inner_apply]
  ring

private theorem plane_self (w : PhaseVector) :
    planeForm w w = ‖(ContinuousLinearMap.id ℝ PhaseVector) w‖ ^ 2 := by
  rw [planeForm_apply, planeRotation_self, add_zero, real_inner_self_eq_norm_sq]
  rfl

private theorem plane_shifted (w : PhaseVector) :
    ‖w‖ ^ 2 ≤ ‖(ContinuousLinearMap.id ℝ PhaseVector) w‖ ^ 2 +
      ‖(ContinuousLinearMap.id ℝ PhaseVector) w‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

private def basisFirst : PhaseVector := WithLp.toLp 2 ![1, 0]
private def basisSecond : PhaseVector := WithLp.toLp 2 ![0, 1]
private def skewSolution : PhaseVector := WithLp.toLp 2 ![2 / 5, -1 / 5]

theorem nonsymmetric_actual_step_preserves_exact_energy :
    planeForm basisFirst basisSecond = 1 ∧ planeForm basisSecond basisFirst = -1 ∧
      resolvent (ContinuousLinearMap.id ℝ PhaseVector) (ContinuousLinearMap.id ℝ PhaseVector)
        planeForm plane_self plane_shifted 1 (by norm_num) basisFirst 0 = skewSolution ∧
      ‖skewSolution‖ ^ 2 + ‖skewSolution - basisFirst‖ ^ 2 + 2 * ‖skewSolution‖ ^ 2 = 1 := by
  have first : planeForm basisFirst basisSecond = 1 := by
    norm_num [planeForm_apply, PiLp.inner_apply, Fin.sum_univ_two, planeRotation, basisFirst, basisSecond]
  have second : planeForm basisSecond basisFirst = -1 := by
    norm_num [planeForm_apply, PiLp.inner_apply, Fin.sum_univ_two, planeRotation, basisFirst, basisSecond]
  have equation : resolventForm (ContinuousLinearMap.id ℝ PhaseVector) planeForm 1 skewSolution =
      resolventLoad (ContinuousLinearMap.id ℝ PhaseVector) (ContinuousLinearMap.id ℝ PhaseVector)
        1 basisFirst 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [resolventForm_apply, resolventLoad_apply, planeForm_apply]
    norm_num [PiLp.inner_apply, Fin.sum_univ_two, planeRotation, basisFirst, skewSolution]
    ring
  refine ⟨first, second, ?_, ?_⟩
  · exact (resolvent_unique (ContinuousLinearMap.id ℝ PhaseVector)
      (ContinuousLinearMap.id ℝ PhaseVector) planeForm plane_self plane_shifted
      1 (by norm_num) basisFirst 0 skewSolution equation).symm
  · norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, skewSolution, basisFirst]

theorem nonpositive_step_counterexample {h : ℝ} (nonpositive : h ≤ 0) :
    (∀ w : ℝ, (0 : ℝ →L[ℝ] StrongDual ℝ ℝ) w w = ‖(0 : ℝ →L[ℝ] ℝ) w‖ ^ 2) ∧
      (∀ w : ℝ, ‖w‖ ^ 2 ≤ ‖(0 : ℝ →L[ℝ] ℝ) w‖ ^ 2 + ‖scalarIdentity w‖ ^ 2) ∧
      ¬IsCoercive (resolventForm scalarIdentity (0 : ℝ →L[ℝ] StrongDual ℝ ℝ) h) := by
  refine ⟨by simp, by simp [scalarIdentity], ?_⟩
  rintro ⟨alpha, positive, lower⟩
  have tested := lower (1 : ℝ)
  rw [resolventForm_apply, real_inner_self_eq_norm_sq] at tested
  norm_num [scalarIdentity] at tested
  have inverse := inv_nonpos.mpr nonpositive
  linarith

theorem primary_shifted (p : Point) (w : FreeSurfaceStateSpace.W p) :
    ‖w‖ ^ 2 ≤ ‖FreeSurfaceStateSpace.formVelocity p w‖ ^ 2 +
      ‖FreeSurfaceStateSpace.stateInclusion p w‖ ^ 2 := by
  simpa only [FreeSurfaceStateSpace.shiftedForm_self] using
    FreeSurfaceStateSpace.shiftedForm_coercive p w

private theorem primary_form (p : Point) (h : ℝ) :
    resolventForm (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.coupledForm p) h =
      FreeSurfaceEvolutionResolvent.resolventForm p h := by
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro v
  rw [resolventForm_apply, FreeSurfaceEvolutionResolvent.resolventForm_apply]

private theorem primary_load (p : Point) (h : ℝ) (x : FreeSurfaceStateSpace.X p)
    (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    resolventLoad (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p) h x f =
      FreeSurfaceEvolutionResolvent.resolventLoad p h x f := by
  apply ContinuousLinearMap.ext
  intro w
  rw [resolventLoad_apply, FreeSurfaceEvolutionResolvent.resolventLoad_apply]

theorem primary_resolvent_commutes (p : Point) (h : ℝ) (positive : 0 < h)
    (x : FreeSurfaceStateSpace.X p) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    resolvent (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p)
        (FreeSurfaceStateSpace.coupledForm p) (FreeSurfaceStateSpace.coupledForm_self p)
        (primary_shifted p) h positive x f = FreeSurfaceEvolutionResolvent.resolvent p h positive x f ∧
      stateStep (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p)
        (FreeSurfaceStateSpace.coupledForm p) (FreeSurfaceStateSpace.coupledForm_self p)
        (primary_shifted p) h positive x f = FreeSurfaceEvolutionResolvent.stateStep p h positive x f := by
  have spec := resolvent_spec (FreeSurfaceStateSpace.stateInclusion p)
    (FreeSurfaceStateSpace.formVelocity p) (FreeSurfaceStateSpace.coupledForm p)
    (FreeSurfaceStateSpace.coupledForm_self p) (primary_shifted p) h positive x f
  rw [primary_form, primary_load] at spec
  have same := FreeSurfaceEvolutionResolvent.resolvent_unique p h positive x f _ spec
  exact ⟨same, congrArg (FreeSurfaceStateSpace.stateInclusion p) same⟩

theorem primary_initial_outside_form_range (p : Point) (h : ℝ) (positive : 0 < h) :
    ∃ x : FreeSurfaceStateSpace.X p,
      (∀ w : FreeSurfaceStateSpace.W p, FreeSurfaceStateSpace.stateInclusion p w ≠ x) ∧
      stateStep (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p)
        (FreeSurfaceStateSpace.coupledForm p) (FreeSurfaceStateSpace.coupledForm_self p)
        (primary_shifted p) h positive x 0 ≠ x ∧
      ∃! w : FreeSurfaceStateSpace.W p,
        h⁻¹ • gram (FreeSurfaceStateSpace.stateInclusion p) w + FreeSurfaceStateSpace.coupledForm p w =
          h⁻¹ • pivot (FreeSurfaceStateSpace.stateInclusion p) x +
            momentum (FreeSurfaceStateSpace.formVelocity p) 0 := by
  have proper := FreeSurfaceStateSpace.stateInclusion_not_surjective p
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨x, outside⟩ := proper
  exact ⟨x, outside, outside _, resolvent_existsUnique (FreeSurfaceStateSpace.stateInclusion p)
    (FreeSurfaceStateSpace.formVelocity p) (FreeSurfaceStateSpace.coupledForm p)
    (FreeSurfaceStateSpace.coupledForm_self p) (primary_shifted p) h positive x 0⟩

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X),
    X →L[ℝ] StrongDual ℝ W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (x : X) (w : W),
    pivot I x w = inner ℝ x (I w) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot_apply

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (x : X),
    ‖pivot I x‖ ≤ ‖I‖ * ‖x‖ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot_norm_le

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X),
    W →L[ℝ] StrongDual ℝ W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (w v : W),
    gram I w v = inner ℝ (I w) (I v) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram_apply

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (w : W),
    ‖gram I w‖ ≤ ‖I‖ ^ 2 * ‖w‖ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram_norm_le

example : ∀ {W V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : W →L[ℝ] V),
    StrongDual ℝ V →L[ℝ] StrongDual ℝ W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum

example : ∀ {W V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : W →L[ℝ] V) (f : StrongDual ℝ V) (w : W),
    momentum P f w = f (P w) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum_apply

example : ∀ {W V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : W →L[ℝ] V) (f : StrongDual ℝ V),
    ‖momentum P f‖ ≤ ‖P‖ * ‖f‖ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum_norm_le

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (A : W →L[ℝ] StrongDual ℝ W) (h : ℝ),
    W →L[ℝ] StrongDual ℝ W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V) (h : ℝ)
    (x : X) (f : StrongDual ℝ V),
    StrongDual ℝ W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad

example : ∀ {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (A : W →L[ℝ] StrongDual ℝ W)
    (h : ℝ) (w v : W),
    resolventForm I A h w v = h⁻¹ * inner ℝ (I w) (I v) + A w v :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_apply

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V) (h : ℝ)
    (x : X) (f : StrongDual ℝ V) (w : W),
    resolventLoad I P h x f w = h⁻¹ * inner ℝ x (I w) + f (P w) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad_apply

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) (w : W),
    min 1 h⁻¹ * ‖w‖ ^ 2 ≤ resolventForm I A h w w :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_lower

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    {h : ℝ} (positive : 0 < h),
    IsCoercive (resolventForm I A h) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_isCoercive

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h),
    W ≃L[ℝ] StrongDual ℝ W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (w : W),
    resolventEquiv I P A self shifted h positive w = resolventForm I A h w :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv_apply

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V),
    W :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V),
    resolventForm I A h (resolvent I P A self shifted h positive x f) = resolventLoad I P h x f :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_spec

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V)
    (w : W) (equation : resolventForm I A h w = resolventLoad I P h x f),
    w = resolvent I P A self shifted h positive x f :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_unique

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V),
    ∃! w : W, h⁻¹ • gram I w + A w = h⁻¹ • pivot I x + momentum P f :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_existsUnique

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) (x : X) (f : StrongDual ℝ V) (w : W)
    (equation : resolventForm I A h w = resolventLoad I P h x f),
    ‖I w‖ ^ 2 - ‖x‖ ^ 2 + ‖I w - x‖ ^ 2 + 2 * h * ‖P w‖ ^ 2 = 2 * h * f (P w) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.discrete_energy_identity

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    {h : ℝ} (positive : 0 < h) (x : X) (f : StrongDual ℝ V) (w : W)
    (equation : resolventForm I A h w = resolventLoad I P h x f),
    ‖I w‖ ^ 2 + ‖I w - x‖ ^ 2 ≤ ‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.discrete_energy_bound

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V),
    X :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V),
    ‖stateStep I P A self shifted h positive x f‖ ≤ Real.sqrt (‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_norm_bound

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x y : X) (f g : StrongDual ℝ V),
    resolvent I P A self shifted h positive (x - y) (f - g) =
      resolvent I P A self shifted h positive x f - resolvent I P A self shifted h positive y g :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_sub

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x y : X) (f g : StrongDual ℝ V),
    ‖stateStep I P A self shifted h positive x f - stateStep I P A self shifted h positive y g‖ ^ 2 +
      ‖(stateStep I P A self shifted h positive x f - stateStep I P A self shifted h positive y g) -
        (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 + h / 2 * ‖f - g‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_comparison

example : ∀ {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x y : X) (f : StrongDual ℝ V),
    ‖stateStep I P A self shifted h positive x f - stateStep I P A self shifted h positive y f‖ ≤ ‖x - y‖ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_same_load_contraction

example : ℝ →L[ℝ] ℝ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarIdentity

example : ℝ →L[ℝ] ℝ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.doubleInclusion

example : ℝ →L[ℝ] StrongDual ℝ ℝ :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarDissipation

example : ‖doubleInclusion 1‖ > ‖(1 : ℝ)‖ ∧
      resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 = 2 / 5 ∧
      stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 = 4 / 5 ∧
      ‖stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0‖ ^ 2 +
        ‖stateStep doubleInclusion scalarIdentity scalarDissipation scalar_self
          (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0 - 1‖ ^ 2 +
        2 * ‖resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
          (scalar_shifted doubleInclusion) 1 (by norm_num) 1 0‖ ^ 2 = 1 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.noncontractive_inclusion_actual_step

example : let f := scalarDissipation 1
    let g := scalarDissipation (-1)
    stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) 1 (by norm_num) 0 f = 1 / 2 ∧
      stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) 1 (by norm_num) 0 g = -1 / 2 ∧
      ‖stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 f -
        stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 g‖ ^ 2 +
        ‖stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 f -
        stateStep scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) 1 (by norm_num) 0 g‖ ^ 2 = (1 / 2 : ℝ) * ‖f - g‖ ^ 2 ∧
      0 < ‖f - g‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.different_loads_sharp_half_coefficient

example : PhaseVector →L[ℝ] PhaseVector :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeRotation

example : PhaseVector →L[ℝ] StrongDual ℝ PhaseVector :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeForm

example : planeForm basisFirst basisSecond = 1 ∧ planeForm basisSecond basisFirst = -1 ∧
      resolvent (ContinuousLinearMap.id ℝ PhaseVector) (ContinuousLinearMap.id ℝ PhaseVector)
        planeForm plane_self plane_shifted 1 (by norm_num) basisFirst 0 = skewSolution ∧
      ‖skewSolution‖ ^ 2 + ‖skewSolution - basisFirst‖ ^ 2 + 2 * ‖skewSolution‖ ^ 2 = 1 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.nonsymmetric_actual_step_preserves_exact_energy

example : ∀ {h : ℝ} (nonpositive : h ≤ 0),
    (∀ w : ℝ, (0 : ℝ →L[ℝ] StrongDual ℝ ℝ) w w = ‖(0 : ℝ →L[ℝ] ℝ) w‖ ^ 2) ∧
      (∀ w : ℝ, ‖w‖ ^ 2 ≤ ‖(0 : ℝ →L[ℝ] ℝ) w‖ ^ 2 + ‖scalarIdentity w‖ ^ 2) ∧
      ¬IsCoercive (resolventForm scalarIdentity (0 : ℝ →L[ℝ] StrongDual ℝ ℝ) h) :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.nonpositive_step_counterexample

example : ∀ (p : Point) (w : FreeSurfaceStateSpace.W p),
    ‖w‖ ^ 2 ≤ ‖FreeSurfaceStateSpace.formVelocity p w‖ ^ 2 +
      ‖FreeSurfaceStateSpace.stateInclusion p w‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_shifted

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h)
    (x : FreeSurfaceStateSpace.X p) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)),
    resolvent (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p)
        (FreeSurfaceStateSpace.coupledForm p) (FreeSurfaceStateSpace.coupledForm_self p)
        (primary_shifted p) h positive x f = FreeSurfaceEvolutionResolvent.resolvent p h positive x f ∧
      stateStep (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p)
        (FreeSurfaceStateSpace.coupledForm p) (FreeSurfaceStateSpace.coupledForm_self p)
        (primary_shifted p) h positive x f = FreeSurfaceEvolutionResolvent.stateStep p h positive x f :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_resolvent_commutes

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h),
    ∃ x : FreeSurfaceStateSpace.X p,
      (∀ w : FreeSurfaceStateSpace.W p, FreeSurfaceStateSpace.stateInclusion p w ≠ x) ∧
      stateStep (FreeSurfaceStateSpace.stateInclusion p) (FreeSurfaceStateSpace.formVelocity p)
        (FreeSurfaceStateSpace.coupledForm p) (FreeSurfaceStateSpace.coupledForm_self p)
        (primary_shifted p) h positive x 0 ≠ x ∧
      ∃! w : FreeSurfaceStateSpace.W p,
        h⁻¹ • gram (FreeSurfaceStateSpace.stateInclusion p) w + FreeSurfaceStateSpace.coupledForm p w =
          h⁻¹ • pivot (FreeSurfaceStateSpace.stateInclusion p) x +
            momentum (FreeSurfaceStateSpace.formVelocity p) 0 :=
  @Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_initial_outside_form_range

end PublicStatementGuards

section PublicValueGuards

set_option linter.unusedVariables false

example {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot I =
      ((ContinuousLinearMap.compL ℝ W X ℝ).flip I).comp
    (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap := rfl

example {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram I =
      (pivot I).comp I := rfl

example {W V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : W →L[ℝ] V) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum P =
      (ContinuousLinearMap.compL ℝ W V ℝ).flip P := rfl

example {W X: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (I : W →L[ℝ] X) (A : W →L[ℝ] StrongDual ℝ W) (h : ℝ) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm I A h =
      h⁻¹ • gram I + A := rfl

example {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V) (h : ℝ)
    (x : X) (f : StrongDual ℝ V) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad I P h x f =
      h⁻¹ • pivot I x + momentum P f := rfl

example {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv I P A self shifted h positive =
      (resolventForm_isCoercive I P A self shifted positive).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv := rfl

example {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent I P A self shifted h positive x f =
      (resolventEquiv I P A self shifted h positive).symm (resolventLoad I P h x f) := rfl

example {W X V: Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace W]
    (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : ℝ) (positive : 0 < h) (x : X) (f : StrongDual ℝ V) :
    Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep I P A self shifted h positive x f =
      I (resolvent I P A self shifted h positive x f) := rfl

example  :
    Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarIdentity =
      ContinuousLinearMap.id ℝ ℝ := rfl

example  :
    Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.doubleInclusion =
      (2 : ℝ) • scalarIdentity := rfl

example  :
    Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarDissipation =
      (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap := rfl

example  :
    Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeRotation =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1,
      PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0]) := rfl

example  :
    Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeForm =
      (InnerProductSpace.toDual ℝ PhaseVector).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ PhaseVector + planeRotation) := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram_apply

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum_apply

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_apply

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad_apply

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_lower

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_isCoercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm_isCoercive

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventEquiv_apply

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_spec

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_unique

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_existsUnique

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.discrete_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.discrete_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.discrete_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.discrete_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_norm_bound

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent_sub

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_comparison

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_same_load_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStep.stateStep_same_load_contraction

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarIdentity

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.doubleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.doubleInclusion

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarDissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.scalarDissipation

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.noncontractive_inclusion_actual_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.noncontractive_inclusion_actual_step

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.different_loads_sharp_half_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.different_loads_sharp_half_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeRotation

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.planeForm

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.nonsymmetric_actual_step_preserves_exact_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.nonsymmetric_actual_step_preserves_exact_energy

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.nonpositive_step_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.nonpositive_step_counterexample

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_shifted

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_resolvent_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_resolvent_commutes

/-- info: 'Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_initial_outside_form_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceImplicitHilbertStepRegressions.primary_initial_outside_form_range
