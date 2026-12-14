import Navier.Semantics.FreeSurfaceModeResolvent
import Navier.Semantics.FreeSurfaceModeStateSpaceRegressions

/-! Actual higher-mode equilibria, unrestricted initial data and primary bridges. -/

namespace Navier.Semantics.FreeSurfaceModeResolventRegressions

open FreeSurfaceCellCertificate FreeSurfacePrimitive FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpace
open FreeSurfaceModeStateSpaceRegressions FreeSurfaceModeResolvent
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def normalLoad (p : Point) (k : Frequency) (coeff : PhaseVector) : StrongDual ℝ (V p k) :=
  (InnerProductSpace.toDual ℝ PhaseVector coeff).comp ((normalTrace p k).comp (inclusion p k))

private theorem normalLoad_apply (p : Point) (k : Frequency) (coeff : PhaseVector) (v : V p k) :
    normalLoad p k coeff v = inner ℝ coeff (normalTrace p k (inclusion p k v)) := rfl

private def signedHeight : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), -1]

private theorem signedHeight_norm_sq : ‖signedHeight‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num [signedHeight]

private theorem signed_load_nonzero (p : Point) (k : Frequency) :
    normalLoad p k (restoringWeight p k • signedHeight) ≠ 0 := by
  intro zero
  have all : (fun u : H p k => inner ℝ (restoringWeight p k • signedHeight) (normalTrace p k u)) =
      (fun _ => (0 : ℝ)) :=
    (inclusion_dense p k).equalizer (by fun_prop) (by fun_prop) (by
      funext v
      change normalLoad p k (restoringWeight p k • signedHeight) v = 0
      rw [zero, zero_apply])
  have tested := congrFun all (energyData p k ![one, -one] (fun _ => 0))
  have tr : normalTrace p k (energyData p k ![one, -one] (fun _ => 0)) = signedHeight := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [normalTrace_energyData, signedHeight, trace_one]
  rw [tr, real_inner_smul_left] at tested
  change restoringWeight p k * inner ℝ signedHeight signedHeight = 0 at tested
  rw [real_inner_self_eq_norm_sq, signedHeight_norm_sq] at tested
  nlinarith [restoringWeight_pos p k]

private theorem equilibrium (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (eta : PhaseVector) :
    resolvent p k h positive (encodeState p k 0 eta) (normalLoad p k (restoringWeight p k • eta)) =
      encodeForm p k 0 eta ∧
    stateStep p k h positive (encodeState p k 0 eta) (normalLoad p k (restoringWeight p k • eta)) =
      encodeState p k 0 eta := by
  have force : coupledForm p k (encodeForm p k 0 eta) =
      momentumInsert p k (normalLoad p k (restoringWeight p k • eta)) := by
    ext test
    simp only [coupledForm_apply, encodeForm_velocity, encodeForm_heightEnergy,
      inner_zero_left, map_zero, sub_zero, zero_add, momentumInsert_apply,
      normalLoad_apply, energyNormalTrace_apply, real_inner_smul_left, inner_smul_right]
    rw [← heightScale_sq]
    ring
  have included : stateInclusion p k (encodeForm p k 0 eta) = encodeState p k 0 eta := by
    rw [stateInclusion_encodeForm, map_zero]
  have solution := (resolvent_unique p k h positive (encodeState p k 0 eta)
    (normalLoad p k (restoringWeight p k • eta)) (encodeForm p k 0 eta)
    (by rw [included, force])).symm
  exact ⟨solution, by rw [stateStep, solution, included]⟩

theorem zero_state_zero_load (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) :
    resolvent p k h positive 0 0 = 0 ∧ stateStep p k h positive 0 0 = 0 := by
  have solution := (resolvent_unique p k h positive 0 0 0 (by simp)).symm
  exact ⟨solution, by rw [stateStep, solution, map_zero]⟩

theorem signed_diagonal_equilibrium (h : ℝ) (positive : 0 < h) :
    normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1]) ≠ 0 ∧
    physicalHeight nominalPoint diagonal
      (stateStep nominalPoint diagonal h positive (encodeState nominalPoint diagonal 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
        (normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1]))) =
      WithLp.toLp 2 ![(1 : ℝ), -1] ∧
    ‖stateStep nominalPoint diagonal h positive (encodeState nominalPoint diagonal 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
      (normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1]))‖ ^ 2 = 6 := by
  refine ⟨signed_load_nonzero nominalPoint diagonal, ?_, ?_⟩
  · rw [(equilibrium nominalPoint diagonal h positive _).2, encodeState_physicalHeight]
  · rw [(equilibrium nominalPoint diagonal h positive _).2]
    exact diagonal_signed_joint_height_weight

theorem signed_double_equilibrium (h : ℝ) (positive : 0 < h) :
    normalLoad nominalPoint doubleX (restoringWeight nominalPoint doubleX • WithLp.toLp 2 ![(1 : ℝ), -1]) ≠ 0 ∧
    physicalHeight nominalPoint doubleX
      (stateStep nominalPoint doubleX h positive (encodeState nominalPoint doubleX 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
        (normalLoad nominalPoint doubleX (restoringWeight nominalPoint doubleX • WithLp.toLp 2 ![(1 : ℝ), -1]))) =
      WithLp.toLp 2 ![(1 : ℝ), -1] ∧
    ‖stateStep nominalPoint doubleX h positive (encodeState nominalPoint doubleX 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
      (normalLoad nominalPoint doubleX (restoringWeight nominalPoint doubleX • WithLp.toLp 2 ![(1 : ℝ), -1]))‖ ^ 2 = 10 := by
  refine ⟨signed_load_nonzero nominalPoint doubleX, ?_, ?_⟩
  · rw [(equilibrium nominalPoint doubleX h positive _).2, encodeState_physicalHeight]
  · rw [(equilibrium nominalPoint doubleX h positive _).2]
    exact double_signed_joint_height_weight

theorem nonform_initial_state_has_unique_changed_step (p : Point) (h : ℝ) (positive : 0 < h)
    (eta : PhaseVector) :
    ∃ x : X p doubleX, physicalHeight p doubleX x = eta ∧
      transverseValue p doubleX (velocity p doubleX x) 0 = one ∧
      x ∉ (stateInclusion p doubleX).range ∧ stateStep p doubleX h positive x 0 ≠ x ∧
      ∃! w : W p doubleX, h⁻¹ • pivot p doubleX (stateInclusion p doubleX w) + coupledForm p doubleX w =
        h⁻¹ • pivot p doubleX x + momentumInsert p doubleX 0 := by
  obtain ⟨x, height, transverse, _, outside⟩ := arbitrary_transverse_initial_state_is_not_a_form_lift p eta
  refine ⟨x, height, transverse, outside, ?_, resolvent_existsUnique p doubleX h positive x 0⟩
  intro unchanged
  exact outside ⟨resolvent p doubleX h positive x 0, unchanged⟩

theorem distinct_normal_load_produces_nonzero_step_with_half_budget :
    let f := normalLoad nominalPoint diagonal
      (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1])
    0 < ‖stateStep nominalPoint diagonal 2 (by norm_num) 0 f -
      stateStep nominalPoint diagonal 2 (by norm_num) 0 0‖ ^ 2 ∧
    2 * ‖stateStep nominalPoint diagonal 2 (by norm_num) 0 f -
      stateStep nominalPoint diagonal 2 (by norm_num) 0 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  dsimp only
  let f := normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • signedHeight)
  have loadNonzero : f ≠ 0 := signed_load_nonzero nominalPoint diagonal
  have zeroStep := (zero_state_zero_load nominalPoint diagonal 2 (by norm_num)).2
  have nonzeroStep : stateStep nominalPoint diagonal 2 (by norm_num) 0 f ≠ 0 := by
    intro zero
    have zeroForm : resolvent nominalPoint diagonal 2 (by norm_num) 0 f = 0 := by
      apply stateInclusion_injective nominalPoint diagonal
      simpa only [stateStep, map_zero] using zero
    have equation := resolvent_spec nominalPoint diagonal 2 (by norm_num) 0 f
    rw [zero, zeroForm] at equation
    simp only [map_zero, smul_zero, zero_add] at equation
    apply loadNonzero
    ext v
    have tested := congrArg (fun ell : StrongDual ℝ (W nominalPoint diagonal) => ell (energyForm nominalPoint diagonal v 0)) equation
    simpa only [momentumInsert_apply, formVelocity_energyForm, zero_apply] using tested.symm
  have bound := discrete_energy_bound nominalPoint diagonal 2 (by norm_num) 0 f
  rw [norm_zero, sub_zero] at bound
  constructor
  · simpa only [f, signedHeight, zeroStep, sub_zero] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nonzeroStep)
  · simpa only [f, signedHeight, zeroStep, sub_zero] using
      (show 2 * ‖stateStep nominalPoint diagonal 2 (by norm_num) 0 f‖ ^ 2 ≤ ‖f‖ ^ 2 by nlinarith [bound])

theorem equal_signed_load_contracts (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) :
    ‖stateStep p k h positive x (normalLoad p k (restoringWeight p k • WithLp.toLp 2 ![(1 : ℝ), -1])) -
      stateStep p k h positive y (normalLoad p k (restoringWeight p k • WithLp.toLp 2 ![(1 : ℝ), -1]))‖ ≤ ‖x - y‖ :=
  stateStep_same_load_contraction p k h positive x y _

theorem both_unit_directions_resolvent_and_state_commute (p : FreeSurfaceHilbert.AdmittedPoint) (h : ℝ) (positive : 0 < h)
    (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (y : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    formStateUnit p unitX unitX_waveNumber (resolvent (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX h positive x (unitLoadPullback p unitX unitX_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.resolvent p h positive (stateUnit p unitX unitX_waveNumber x) f ∧
    stateUnit p unitX unitX_waveNumber (stateStep (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX h positive x (unitLoadPullback p unitX unitX_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.stateStep p h positive (stateUnit p unitX unitX_waveNumber x) f ∧
    formStateUnit p unitY unitY_waveNumber (resolvent (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY h positive y (unitLoadPullback p unitY unitY_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.resolvent p h positive (stateUnit p unitY unitY_waveNumber y) f ∧
    stateUnit p unitY unitY_waveNumber (stateStep (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY h positive y (unitLoadPullback p unitY unitY_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.stateStep p h positive (stateUnit p unitY unitY_waveNumber y) f :=
  ⟨resolvent_unit p unitX unitX_waveNumber h positive x f, stateStep_unit p unitX unitX_waveNumber h positive x f,
    resolvent_unit p unitY unitY_waveNumber h positive y f, stateStep_unit p unitY unitY_waveNumber h positive y f⟩

section PublicStatementGuards

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (_ : 0 < h)
    (_ : X p k) (_ : StrongDual ℝ (V p k)),
    W p k :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (_ : 0 < h)
    (_ : X p k) (_ : StrongDual ℝ (V p k)),
    X p k :=
  @Navier.Semantics.FreeSurfaceModeResolvent.stateStep

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)),
    h⁻¹ • pivot p k (stateStep p k h positive x f) + coupledForm p k (resolvent p k h positive x f) =
      h⁻¹ • pivot p k x + momentumInsert p k f :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent_spec

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) (test : W p k),
    h⁻¹ * inner ℝ (stateStep p k h positive x f - x) (stateInclusion p k test) +
      coupledForm p k (resolvent p k h positive x f) test = f (formVelocity p k test) :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent_weak

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) (w : W p k)
    (_ : h⁻¹ • pivot p k (stateInclusion p k w) + coupledForm p k w =
      h⁻¹ • pivot p k x + momentumInsert p k f),
    w = resolvent p k h positive x f :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent_unique

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (_ : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)),
    ∃! w : W p k, h⁻¹ • pivot p k (stateInclusion p k w) + coupledForm p k w =
      h⁻¹ • pivot p k x + momentumInsert p k f :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent_existsUnique

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)),
    ‖stateStep p k h positive x f‖ ^ 2 - ‖x‖ ^ 2 + ‖stateStep p k h positive x f - x‖ ^ 2 +
      2 * h * ‖formVelocity p k (resolvent p k h positive x f)‖ ^ 2 =
        2 * h * f (formVelocity p k (resolvent p k h positive x f)) :=
  @Navier.Semantics.FreeSurfaceModeResolvent.discrete_energy_identity

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)),
    ‖stateStep p k h positive x f‖ ^ 2 + ‖stateStep p k h positive x f - x‖ ^ 2 ≤
      ‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeResolvent.discrete_energy_bound

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)),
    ‖stateStep p k h positive x f‖ ≤ Real.sqrt (‖x‖ ^ 2 + h / 2 * ‖f‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceModeResolvent.stateStep_norm_bound

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) (f g : StrongDual ℝ (V p k)),
    resolvent p k h positive (x - y) (f - g) =
      resolvent p k h positive x f - resolvent p k h positive y g :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent_sub

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) (f g : StrongDual ℝ (V p k)),
    ‖stateStep p k h positive x f - stateStep p k h positive y g‖ ^ 2 +
      ‖(stateStep p k h positive x f - stateStep p k h positive y g) - (x - y)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 + h / 2 * ‖f - g‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeResolvent.stateStep_comparison

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k) (f : StrongDual ℝ (V p k)),
    ‖stateStep p k h positive x f - stateStep p k h positive y f‖ ≤ ‖x - y‖ :=
  @Navier.Semantics.FreeSurfaceModeResolvent.stateStep_same_load_contraction

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (h : ℝ) (positive : 0 < h) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)),
    formStateUnit p k unit (resolvent (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k h positive x (unitLoadPullback p k unit f)) =
      FreeSurfaceEvolutionResolvent.resolvent p h positive (stateUnit p k unit x) f :=
  @Navier.Semantics.FreeSurfaceModeResolvent.resolvent_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (h : ℝ) (positive : 0 < h) (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)),
    stateUnit p k unit (stateStep (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k h positive x (unitLoadPullback p k unit f)) =
      FreeSurfaceEvolutionResolvent.stateStep p h positive (stateUnit p k unit x) f :=
  @Navier.Semantics.FreeSurfaceModeResolvent.stateStep_unit

example : ∀ (p : Point) (k : Frequency) (_ : PhaseVector),
    StrongDual ℝ (V p k) :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.normalLoad

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h),
    resolvent p k h positive 0 0 = 0 ∧ stateStep p k h positive 0 0 = 0 :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.zero_state_zero_load

example : ∀ (h : ℝ) (positive : 0 < h),
    normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1]) ≠ 0 ∧
    physicalHeight nominalPoint diagonal
      (stateStep nominalPoint diagonal h positive (encodeState nominalPoint diagonal 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
        (normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1]))) =
      WithLp.toLp 2 ![(1 : ℝ), -1] ∧
    ‖stateStep nominalPoint diagonal h positive (encodeState nominalPoint diagonal 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
      (normalLoad nominalPoint diagonal (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1]))‖ ^ 2 = 6 :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.signed_diagonal_equilibrium

example : ∀ (h : ℝ) (positive : 0 < h),
    normalLoad nominalPoint doubleX (restoringWeight nominalPoint doubleX • WithLp.toLp 2 ![(1 : ℝ), -1]) ≠ 0 ∧
    physicalHeight nominalPoint doubleX
      (stateStep nominalPoint doubleX h positive (encodeState nominalPoint doubleX 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
        (normalLoad nominalPoint doubleX (restoringWeight nominalPoint doubleX • WithLp.toLp 2 ![(1 : ℝ), -1]))) =
      WithLp.toLp 2 ![(1 : ℝ), -1] ∧
    ‖stateStep nominalPoint doubleX h positive (encodeState nominalPoint doubleX 0 (WithLp.toLp 2 ![(1 : ℝ), -1]))
      (normalLoad nominalPoint doubleX (restoringWeight nominalPoint doubleX • WithLp.toLp 2 ![(1 : ℝ), -1]))‖ ^ 2 = 10 :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.signed_double_equilibrium

example : ∀ (p : Point) (h : ℝ) (positive : 0 < h)
    (eta : PhaseVector),
    ∃ x : X p doubleX, physicalHeight p doubleX x = eta ∧
      transverseValue p doubleX (velocity p doubleX x) 0 = one ∧
      x ∉ (stateInclusion p doubleX).range ∧ stateStep p doubleX h positive x 0 ≠ x ∧
      ∃! w : W p doubleX, h⁻¹ • pivot p doubleX (stateInclusion p doubleX w) + coupledForm p doubleX w =
        h⁻¹ • pivot p doubleX x + momentumInsert p doubleX 0 :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.nonform_initial_state_has_unique_changed_step

example :
    let f := normalLoad nominalPoint diagonal
      (restoringWeight nominalPoint diagonal • WithLp.toLp 2 ![(1 : ℝ), -1])
    0 < ‖stateStep nominalPoint diagonal 2 (by norm_num) 0 f -
      stateStep nominalPoint diagonal 2 (by norm_num) 0 0‖ ^ 2 ∧
    2 * ‖stateStep nominalPoint diagonal 2 (by norm_num) 0 f -
      stateStep nominalPoint diagonal 2 (by norm_num) 0 0‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.distinct_normal_load_produces_nonzero_step_with_half_budget

example : ∀ (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x y : X p k),
    ‖stateStep p k h positive x (normalLoad p k (restoringWeight p k • WithLp.toLp 2 ![(1 : ℝ), -1])) -
      stateStep p k h positive y (normalLoad p k (restoringWeight p k • WithLp.toLp 2 ![(1 : ℝ), -1]))‖ ≤ ‖x - y‖ :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.equal_signed_load_contracts

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (h : ℝ) (positive : 0 < h)
    (x : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (y : X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)),
    formStateUnit p unitX unitX_waveNumber (resolvent (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX h positive x (unitLoadPullback p unitX unitX_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.resolvent p h positive (stateUnit p unitX unitX_waveNumber x) f ∧
    stateUnit p unitX unitX_waveNumber (stateStep (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX h positive x (unitLoadPullback p unitX unitX_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.stateStep p h positive (stateUnit p unitX unitX_waveNumber x) f ∧
    formStateUnit p unitY unitY_waveNumber (resolvent (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY h positive y (unitLoadPullback p unitY unitY_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.resolvent p h positive (stateUnit p unitY unitY_waveNumber y) f ∧
    stateUnit p unitY unitY_waveNumber (stateStep (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY h positive y (unitLoadPullback p unitY unitY_waveNumber f)) =
      FreeSurfaceEvolutionResolvent.stateStep p h positive (stateUnit p unitY unitY_waveNumber y) f :=
  @Navier.Semantics.FreeSurfaceModeResolventRegressions.both_unit_directions_resolvent_and_state_commute

end PublicStatementGuards

section PublicValueGuards

example (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) (x : X p k) (f : StrongDual ℝ (V p k)) :
    resolvent p k h positive x f =
      FreeSurfaceImplicitHilbertStep.resolvent (stateInclusion p k) (formVelocity p k)
        (coupledForm p k) (coupledForm_self p k)
        (fun w => by simpa only [shiftedForm_self] using shiftedForm_coercive p k w) h positive x f := rfl

example (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) (x : X p k) (f : StrongDual ℝ (V p k)) :
    stateStep p k h positive x f = stateInclusion p k (resolvent p k h positive x f) := rfl

example (p : Point) (k : Frequency) (coeff : PhaseVector) :
    normalLoad p k coeff =
      (InnerProductSpace.toDual ℝ PhaseVector coeff).comp ((normalTrace p k).comp (inclusion p k)) := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceModeResolventRegressions

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.stateStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.stateStep

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent_spec

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent_weak

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent_unique

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent_existsUnique

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.discrete_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.discrete_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.discrete_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.discrete_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.stateStep_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.stateStep_norm_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent_sub

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.stateStep_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.stateStep_comparison

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.stateStep_same_load_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.stateStep_same_load_contraction

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.resolvent_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.resolvent_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeResolvent.stateStep_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolvent.stateStep_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.normalLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.normalLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.zero_state_zero_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.zero_state_zero_load

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.signed_diagonal_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.signed_diagonal_equilibrium

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.signed_double_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.signed_double_equilibrium

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.nonform_initial_state_has_unique_changed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.nonform_initial_state_has_unique_changed_step

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.distinct_normal_load_produces_nonzero_step_with_half_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.distinct_normal_load_produces_nonzero_step_with_half_budget

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.equal_signed_load_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.equal_signed_load_contracts

/-- info: 'Navier.Semantics.FreeSurfaceModeResolventRegressions.both_unit_directions_resolvent_and_state_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeResolventRegressions.both_unit_directions_resolvent_and_state_commute
