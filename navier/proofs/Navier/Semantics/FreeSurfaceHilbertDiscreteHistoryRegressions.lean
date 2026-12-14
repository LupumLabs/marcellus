import Navier.Semantics.FreeSurfaceHilbertDiscreteHistory
import Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory
import Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions

/-! Actual scalar histories, projection norms and a mass component outside the form range. -/

namespace Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions

open FreeSurfaceImplicitHilbertStep FreeSurfaceCellCertificate
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def scalarIdentity : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

def doubleInclusion : ℝ →L[ℝ] ℝ := (2 : ℝ) • scalarIdentity

def scalarDissipation : ℝ →L[ℝ] StrongDual ℝ ℝ :=
  (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

def quadrupleDissipation : ℝ →L[ℝ] StrongDual ℝ ℝ := (4 : ℝ) • scalarDissipation

def axisInclusion : ℝ →L[ℝ] PhaseVector :=
  scalarIdentity.smulRight (WithLp.toLp 2 ![(1 : ℝ), 0])

def orthogonalInitial : PhaseVector := WithLp.toLp 2 ![(0 : ℝ), 1]

theorem scalar_self (w : ℝ) : scalarDissipation w w = ‖scalarIdentity w‖ ^ 2 :=
  real_inner_self_eq_norm_sq w

theorem scalar_shifted {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : ℝ →L[ℝ] X) (w : ℝ) :
    ‖w‖ ^ 2 ≤ ‖scalarIdentity w‖ ^ 2 + ‖I w‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem quadruple_self (w : ℝ) : quadrupleDissipation w w = ‖doubleInclusion w‖ ^ 2 := by
  change 4 * inner ℝ w w = ‖(2 : ℝ) * w‖ ^ 2
  rw [real_inner_self_eq_norm_sq, norm_mul]
  norm_num [Real.norm_eq_abs, sq_abs, mul_pow]

theorem quadruple_shifted (w : ℝ) :
    ‖w‖ ^ 2 ≤ ‖doubleInclusion w‖ ^ 2 + ‖scalarIdentity w‖ ^ 2 :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem scalar_dual_norm (q : ℝ) : ‖scalarDissipation q‖ = ‖q‖ := by
  change ‖InnerProductSpace.toDual ℝ ℝ q‖ = ‖q‖
  exact LinearIsometryEquiv.norm_map _ q

theorem doubleInclusion_norm : ‖doubleInclusion‖ = 2 := by
  norm_num [doubleInclusion, scalarIdentity, norm_smul]

theorem axis_pivot_kills_orthogonal_initial :
    pivot axisInclusion orthogonalInitial = 0 ∧ ‖orthogonalInitial‖ ^ 2 = 1 ∧
      ¬Function.Surjective axisInclusion := by
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [pivot_apply, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [axisInclusion, orthogonalInitial, scalarIdentity]
  · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [orthogonalInitial]
  · intro onto
    obtain ⟨r, represented⟩ := onto orthogonalInitial
    have second := congrArg (fun x : PhaseVector => x 1) represented
    norm_num [axisInclusion, orthogonalInitial, scalarIdentity] at second

theorem scalar_resolvent_formula (h : ℝ) (positive : 0 < h) (x q : ℝ) :
    resolvent scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) h positive x (scalarDissipation q) = (x + h * q) / (1 + h) := by
  symm
  apply resolvent_unique scalarIdentity scalarIdentity scalarDissipation scalar_self
    (scalar_shifted scalarIdentity) h positive x (scalarDissipation q)
  apply ContinuousLinearMap.ext
  intro v
  rw [resolventForm_apply, resolventLoad_apply]
  change h⁻¹ * inner ℝ ((x + h * q) / (1 + h)) v + inner ℝ ((x + h * q) / (1 + h)) v =
    h⁻¹ * inner ℝ x v + inner ℝ q v
  simp only [Real.inner_apply]
  field_simp [positive.ne', (show 1 + h ≠ 0 by linarith)]

theorem doubled_resolvent_formula (h : ℝ) (positive : 0 < h) (x q : ℝ) :
    resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted doubleInclusion) h positive x (scalarDissipation q) =
      (2 * x + h * q) / (4 + h) := by
  symm
  apply resolvent_unique doubleInclusion scalarIdentity scalarDissipation scalar_self
    (scalar_shifted doubleInclusion) h positive x (scalarDissipation q)
  apply ContinuousLinearMap.ext
  intro v
  rw [resolventForm_apply, resolventLoad_apply]
  change h⁻¹ * inner ℝ (2 * ((2 * x + h * q) / (4 + h))) (2 * v) +
      inner ℝ ((2 * x + h * q) / (4 + h)) v = h⁻¹ * inner ℝ x (2 * v) + inner ℝ q v
  simp only [Real.inner_apply]
  field_simp [positive.ne', (show 4 + h ≠ 0 by linarith)]
  ring

theorem doubled_projection_cancelled_first_form (h : ℝ) (positive : 0 < h) (q : ℝ) :
    resolvent scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
      quadruple_shifted h positive (-h * (2 * q)) (scalarDissipation q) = 0 ∧
      momentum doubleInclusion (scalarDissipation q) = scalarDissipation (2 * q) := by
  refine ⟨?_, ?_⟩
  · symm
    apply resolvent_unique scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
      quadruple_shifted h positive (-h * (2 * q)) (scalarDissipation q)
    apply ContinuousLinearMap.ext
    intro v
    rw [resolventForm_apply, resolventLoad_apply]
    change h⁻¹ * inner ℝ 0 v + 4 * inner ℝ 0 v =
      h⁻¹ * inner ℝ (-h * (2 * q)) v + inner ℝ q (2 * v)
    simp only [Real.inner_apply]
    field_simp [positive.ne']
    ring
  · apply ContinuousLinearMap.ext
    intro v
    rw [momentum_apply]
    change inner ℝ q (2 * v) = inner ℝ (2 * q) v
    simp only [Real.inner_apply]
    ring

theorem axis_resolvent_discards_unrepresented_mass (h : ℝ) (positive : 0 < h) :
    resolvent axisInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted axisInclusion) h positive orthogonalInitial 0 = 0 := by
  symm
  apply resolvent_unique axisInclusion scalarIdentity scalarDissipation scalar_self
    (scalar_shifted axisInclusion) h positive orthogonalInitial 0
  rw [resolventForm, map_zero, resolventLoad, axis_pivot_kills_orthogonal_initial.1,
    smul_zero, map_zero, add_zero]

open FreeSurfaceHilbertDiscreteHistory

def unequalSteps : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]

def oppositeLoads : Fin 2 → StrongDual ℝ ℝ := ![scalarDissipation 1, scalarDissipation (-1)]

local notation "scalarState" =>
  state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
local notation "scalarForm" =>
  formState scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)

theorem unequal_two_steps_with_opposite_signed_loads :
    scalarForm unequalSteps oppositeLoads 1 0 = 1 ∧
      scalarState unequalSteps oppositeLoads 1 1 (by omega) = 1 ∧
      scalarForm unequalSteps oppositeLoads 1 1 = -1 / 2 ∧
      scalarState unequalSteps oppositeLoads 1 2 (by omega) = -1 / 2 := by
  have firstForm : scalarForm unequalSteps oppositeLoads 1 0 = 1 := by
    change resolvent scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) 1 (by norm_num) 1 (scalarDissipation 1) = 1
    rw [scalar_resolvent_formula]
    norm_num
  have firstState : scalarState unequalSteps oppositeLoads 1 1 (by omega) = 1 := by
    change scalarIdentity (scalarForm unequalSteps oppositeLoads 1 0) = 1
    rw [firstForm]
    rfl
  have secondForm : scalarForm unequalSteps oppositeLoads 1 1 = -1 / 2 := by
    change resolvent scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) 3 (by norm_num)
      (scalarState unequalSteps oppositeLoads 1 1 (by omega)) (scalarDissipation (-1)) = -1 / 2
    rw [firstState, scalar_resolvent_formula]
    norm_num
  refine ⟨firstForm, firstState, secondForm, ?_⟩
  change scalarIdentity (scalarForm unequalSteps oppositeLoads 1 1) = -1 / 2
  rw [secondForm]
  rfl

theorem unequal_signed_energy_and_half_load_budget :
    incrementEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 9 / 4 ∧
      velocityEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 7 / 4 ∧
      work scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 5 / 2 ∧
      loadEnergy unequalSteps oppositeLoads 2 (by omega) = 4 ∧
      elapsed unequalSteps 2 (by omega) = 4 ∧
      ‖scalarState unequalSteps oppositeLoads 1 2 (by omega)‖ ^ 2 +
        incrementEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) ≤ 3 := by
  obtain ⟨firstForm, firstState, secondForm, _⟩ := unequal_two_steps_with_opposite_signed_loads
  have increments : incrementEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 9 / 4 := by
    change (∑ i : Fin 2, ‖increment scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 i‖ ^ 2) = _
    rw [Fin.sum_univ_two]
    change ‖scalarIdentity (scalarForm unequalSteps oppositeLoads 1 0) - 1‖ ^ 2 +
      ‖scalarIdentity (scalarForm unequalSteps oppositeLoads 1 1) -
        scalarState unequalSteps oppositeLoads 1 1 (by omega)‖ ^ 2 = _
    rw [firstForm, firstState, secondForm]
    norm_num [scalarIdentity]
  have velocities : velocityEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 7 / 4 := by
    change (∑ i : Fin 2, (unequalSteps i).1 *
      ‖scalarIdentity (scalarForm unequalSteps oppositeLoads 1 i)‖ ^ 2) = _
    rw [Fin.sum_univ_two]
    rw [firstForm, secondForm]
    norm_num [unequalSteps, scalarIdentity]
  have works : work scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 5 / 2 := by
    change (∑ i : Fin 2, (unequalSteps i).1 *
      oppositeLoads i (scalarIdentity (scalarForm unequalSteps oppositeLoads 1 i))) = _
    rw [Fin.sum_univ_two, firstForm, secondForm]
    change (1 : ℝ) * inner ℝ (1 : ℝ) 1 + 3 * inner ℝ (-1 : ℝ) (-1 / 2) = 5 / 2
    norm_num [Real.inner_apply]
  have loads : loadEnergy unequalSteps oppositeLoads 2 (by omega) = 4 := by
    change (∑ i : Fin 2, (unequalSteps i).1 * ‖oppositeLoads i‖ ^ 2) = _
    rw [Fin.sum_univ_two]
    norm_num [unequalSteps, oppositeLoads, scalar_dual_norm]
  refine ⟨increments, velocities, works, loads, ?_, ?_⟩
  · change (∑ i : Fin 2, (unequalSteps i).1) = _
    rw [Fin.sum_univ_two]
    norm_num [unequalSteps]
  · have bound := energy_increment_bound scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega)
    simpa only [loads, show ‖(1 : ℝ)‖ ^ 2 + 4 / 2 = 3 by norm_num] using bound

theorem noncontractive_inclusion_keeps_actual_successive_calls :
    ‖doubleInclusion‖ = 2 ∧
      state doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 (by omega) = 6 / 5 ∧
      formState doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 = -3 / 35 ∧
      state doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 2 (by omega) = -6 / 35 := by
  have first : state doubleInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 (by omega) = 6 / 5 := by
    change doubleInclusion (resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted doubleInclusion) 1 (by norm_num) 1 (scalarDissipation 1)) = _
    rw [doubled_resolvent_formula]
    norm_num [doubleInclusion, scalarIdentity]
  have secondForm : formState doubleInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 = -3 / 35 := by
    change resolvent doubleInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted doubleInclusion) 3 (by norm_num)
      (state doubleInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 (by omega))
      (scalarDissipation (-1)) = _
    rw [first, doubled_resolvent_formula]
    norm_num
  refine ⟨doubleInclusion_norm, first, secondForm, ?_⟩
  change doubleInclusion (formState doubleInclusion scalarIdentity scalarDissipation scalar_self
    (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1) = _
  rw [secondForm]
  norm_num [doubleInclusion, scalarIdentity]

theorem doubled_projection_history_has_no_form_energy (h : {r : ℝ // 0 < r}) (q : ℝ) :
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
    let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => scalarDissipation q
    let initial := -h.1 * (2 * q)
    formState scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
        quadruple_shifted steps loads initial 0 = 0 ∧
      formEnergy scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
        quadruple_shifted steps loads initial 1 (by omega) = 0 ∧
      dualEnergy scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
        quadruple_shifted steps loads initial 1 (by omega) = 4 * h.1 * ‖q‖ ^ 2 ∧
      loadEnergy steps loads 1 (by omega) = h.1 * ‖q‖ ^ 2 := by
  intro steps loads initial
  have form : formState scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
      quadruple_shifted steps loads initial 0 = 0 :=
    (doubled_projection_cancelled_first_form h.1 h.2 q).1
  have dual : dualDerivative scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
      quadruple_shifted steps loads initial 0 = scalarDissipation (2 * q) := by
    rw [dualDerivative_balance, form, map_zero, sub_zero]
    exact (doubled_projection_cancelled_first_form h.1 h.2 q).2
  refine ⟨form, ?_, ?_, ?_⟩
  · change (∑ i : Fin 1, (steps i).1 * ‖formState scalarIdentity doubleInclusion
      quadrupleDissipation quadruple_self quadruple_shifted steps loads initial i‖ ^ 2) = _
    rw [Fin.sum_univ_one, form]
    simp
  · change (∑ i : Fin 1, (steps i).1 * ‖dualDerivative scalarIdentity doubleInclusion
      quadrupleDissipation quadruple_self quadruple_shifted steps loads initial i‖ ^ 2) = _
    rw [Fin.sum_univ_one, dual, scalar_dual_norm, norm_mul]
    norm_num [steps, mul_pow]
    ring
  · change (∑ i : Fin 1, (steps i).1 * ‖loads i‖ ^ 2) = _
    rw [Fin.sum_univ_one]
    simp only [loads, steps, scalar_dual_norm]

theorem unit_projection_coefficient_fails_without_form_energy
    (h : {r : ℝ // 0 < r}) (q : ℝ) (nonzero : q ≠ 0) :
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
    let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => scalarDissipation q
    let initial := -h.1 * (2 * q)
    scalarDissipation q ≠ 0 ∧
      ¬(dualEnergy scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
          quadruple_shifted steps loads initial 1 (by omega) ≤ 2 * loadEnergy steps loads 1 (by omega) +
        2 * ‖quadrupleDissipation‖ ^ 2 * formEnergy scalarIdentity doubleInclusion
          quadrupleDissipation quadruple_self quadruple_shifted steps loads initial 1 (by omega)) := by
  intro steps loads initial
  obtain ⟨_, form, dual, load⟩ := doubled_projection_history_has_no_form_energy h q
  refine ⟨?_, ?_⟩
  · intro zero
    have contradiction := scalar_dual_norm q
    rw [zero, norm_zero] at contradiction
    exact nonzero (norm_eq_zero.mp contradiction.symm)
  · rw [form, dual, load, mul_zero, add_zero]
    have positive : 0 < h.1 * ‖q‖ ^ 2 := mul_pos h.2 (sq_pos_of_pos (norm_pos_iff.mpr nonzero))
    nlinarith

theorem nonsurjective_first_history_retains_the_mass_increment
    (h : {r : ℝ // 0 < r}) :
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
    let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => 0
    formState axisInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = 0 ∧
      state axisInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted axisInclusion) steps loads orthogonalInitial 1 (by omega) = 0 ∧
      increment axisInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = -orthogonalInitial ∧
      incrementEnergy axisInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted axisInclusion) steps loads orthogonalInitial 1 (by omega) = 1 ∧
      dualDerivative axisInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = 0 := by
  intro steps loads
  have form : formState axisInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = 0 :=
    axis_resolvent_discards_unrepresented_mass h.1 h.2
  have jump : increment axisInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = -orthogonalInitial := by
    rw [increment, form, map_zero]
    simp only [state, zero_sub]
  refine ⟨form, ?_, jump, ?_, ?_⟩
  · change axisInclusion (formState axisInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted axisInclusion) steps loads orthogonalInitial 0) = 0
    rw [form, map_zero]
  · change (∑ i : Fin 1, ‖increment axisInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted axisInclusion) steps loads orthogonalInitial i‖ ^ 2) = _
    rw [Fin.sum_univ_one, jump, norm_neg, axis_pivot_kills_orthogonal_initial.2.1]
  · rw [dualDerivative_balance, form, map_zero]
    simp only [map_zero, sub_self]

section EmptyHistory

variable {W X V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem zero_steps_keep_arbitrary_initial_only (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ V) (initial : X) :
    state I P A self shifted h f initial 0 (by omega) = initial ∧
      elapsed h 0 (by omega) = 0 ∧ loadEnergy h f 0 (by omega) = 0 ∧
      incrementEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
      velocityEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
      formEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
      dualEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
      work I P A self shifted h f initial 0 (by omega) = 0 := by
  simp [state, elapsed, loadEnergy, incrementEnergy, velocityEnergy, formEnergy, dualEnergy, work]

end EmptyHistory

section PrimaryContact

variable (p : FreeSurfaceHilbert.Point)

theorem primary_shifted (w : FreeSurfaceStateSpace.W p) :
    ‖w‖ ^ 2 ≤ ‖FreeSurfaceStateSpace.formVelocity p w‖ ^ 2 +
      ‖FreeSurfaceStateSpace.stateInclusion p w‖ ^ 2 := by
  simpa only [FreeSurfaceStateSpace.shiftedForm_self] using
    FreeSurfaceStateSpace.shiftedForm_coercive p w

local notation "prI" => (FreeSurfaceStateSpace.stateInclusion p)
local notation "prP" => (FreeSurfaceStateSpace.formVelocity p)
local notation "prA" => (FreeSurfaceStateSpace.coupledForm p)
local notation "prSelf" => (FreeSurfaceStateSpace.coupledForm_self p)
local notation "prShifted" => (primary_shifted p)
local notation "prState" => (state prI prP prA prSelf prShifted)
local notation "prForm" => (formState prI prP prA prSelf prShifted)

private theorem primary_resolvent_form (h : ℝ) :
    resolventForm prI prA h = FreeSurfaceEvolutionResolvent.resolventForm p h := by
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro v
  rw [resolventForm_apply, FreeSurfaceEvolutionResolvent.resolventForm_apply]

private theorem primary_resolvent_load (h : ℝ) (x : FreeSurfaceStateSpace.X p)
    (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    resolventLoad prI prP h x f = FreeSurfaceEvolutionResolvent.resolventLoad p h x f := by
  apply ContinuousLinearMap.ext
  intro w
  rw [resolventLoad_apply, FreeSurfaceEvolutionResolvent.resolventLoad_apply]

private theorem primary_resolvent_and_step (h : ℝ) (positive : 0 < h)
    (x : FreeSurfaceStateSpace.X p) (f : StrongDual ℝ (FreeSurfaceHilbert.V p)) :
    resolvent prI prP prA prSelf prShifted h positive x f =
        FreeSurfaceEvolutionResolvent.resolvent p h positive x f ∧
      stateStep prI prP prA prSelf prShifted h positive x f =
        FreeSurfaceEvolutionResolvent.stateStep p h positive x f := by
  have equation := resolvent_spec prI prP prA prSelf prShifted h positive x f
  rw [primary_resolvent_form, primary_resolvent_load] at equation
  have same := FreeSurfaceEvolutionResolvent.resolvent_unique p h positive x f _ equation
  exact ⟨same, congrArg prI same⟩

theorem primary_history_state_transport {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p)) (initial : FreeSurfaceStateSpace.X p)
    (m : ℕ) (bound : m ≤ n) :
    prState h f initial m bound = FreeSurfaceEvolutionDiscreteHistory.state p h f initial m bound := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
    change stateStep prI prP prA prSelf prShifted (h i).1 (h i).2
      (prState h f initial m (Nat.le_of_succ_le bound)) (f i) =
      FreeSurfaceEvolutionResolvent.stateStep p (h i).1 (h i).2
        (FreeSurfaceEvolutionDiscreteHistory.state p h f initial m (Nat.le_of_succ_le bound)) (f i)
    rw [ih (Nat.le_of_succ_le bound), (primary_resolvent_and_step p (h i).1 (h i).2 _ _).2]

theorem primary_history_form_and_increment_transport {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p)) (initial : FreeSurfaceStateSpace.X p)
    (i : Fin n) :
    prForm h f initial i = FreeSurfaceEvolutionDiscreteHistory.formState p h f initial i ∧
      increment prI prP prA prSelf prShifted h f initial i =
        FreeSurfaceEvolutionDiscreteHistory.increment p h f initial i := by
  have form : prForm h f initial i = FreeSurfaceEvolutionDiscreteHistory.formState p h f initial i := by
    unfold formState FreeSurfaceEvolutionDiscreteHistory.formState
    rw [primary_history_state_transport]
    exact (primary_resolvent_and_step p (h i).1 (h i).2 _ _).1
  refine ⟨form, ?_⟩
  unfold increment FreeSurfaceEvolutionDiscreteHistory.increment
  rw [form, primary_history_state_transport]

theorem primary_history_dual_transport {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p)) (initial : FreeSurfaceStateSpace.X p)
    (i : Fin n) :
    dualDerivative prI prP prA prSelf prShifted h f initial i =
      FreeSurfaceEvolutionDiscreteHistory.dualDerivative p h f initial i := by
  unfold dualDerivative FreeSurfaceEvolutionDiscreteHistory.dualDerivative
  rw [(primary_history_form_and_increment_transport p h f initial i).2,
    FreeSurfaceHilbertTimeRegularizationRegressions.primary_pivot_specialization]

theorem primary_history_preserves_all_energy_and_work_sums {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (initial : FreeSurfaceStateSpace.X p) (m : ℕ) (bound : m ≤ n) :
    elapsed h m bound = FreeSurfaceEvolutionDiscreteHistory.elapsed h m bound ∧
      loadEnergy h f m bound = FreeSurfaceEvolutionDiscreteHistory.loadEnergy p h f m bound ∧
      incrementEnergy prI prP prA prSelf prShifted h f initial m bound =
        FreeSurfaceEvolutionDiscreteHistory.incrementEnergy p h f initial m bound ∧
      velocityEnergy prI prP prA prSelf prShifted h f initial m bound =
        FreeSurfaceEvolutionDiscreteHistory.velocityEnergy p h f initial m bound ∧
      formEnergy prI prP prA prSelf prShifted h f initial m bound =
        FreeSurfaceEvolutionDiscreteHistory.formEnergy p h f initial m bound ∧
      dualEnergy prI prP prA prSelf prShifted h f initial m bound =
        FreeSurfaceEvolutionDiscreteHistory.dualEnergy p h f initial m bound ∧
      work prI prP prA prSelf prShifted h f initial m bound =
        FreeSurfaceEvolutionDiscreteHistory.work p h f initial m bound := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ i : Fin m, ‖increment prI prP prA prSelf prShifted h f initial (i.castLE bound)‖ ^ 2) =
      ∑ i : Fin m, ‖FreeSurfaceEvolutionDiscreteHistory.increment p h f initial (i.castLE bound)‖ ^ 2
    apply Finset.sum_congr rfl
    intro i _
    rw [(primary_history_form_and_increment_transport p h f initial (i.castLE bound)).2]
  · change (∑ i : Fin m, (h (i.castLE bound)).1 * ‖prP (prForm h f initial (i.castLE bound))‖ ^ 2) =
      ∑ i : Fin m, (h (i.castLE bound)).1 *
        ‖prP (FreeSurfaceEvolutionDiscreteHistory.formState p h f initial (i.castLE bound))‖ ^ 2
    apply Finset.sum_congr rfl
    intro i _
    rw [(primary_history_form_and_increment_transport p h f initial (i.castLE bound)).1]
  · change (∑ i : Fin m, (h (i.castLE bound)).1 * ‖prForm h f initial (i.castLE bound)‖ ^ 2) =
      ∑ i : Fin m, (h (i.castLE bound)).1 *
        ‖FreeSurfaceEvolutionDiscreteHistory.formState p h f initial (i.castLE bound)‖ ^ 2
    apply Finset.sum_congr rfl
    intro i _
    rw [(primary_history_form_and_increment_transport p h f initial (i.castLE bound)).1]
  · change (∑ i : Fin m, (h (i.castLE bound)).1 *
      ‖dualDerivative prI prP prA prSelf prShifted h f initial (i.castLE bound)‖ ^ 2) =
      ∑ i : Fin m, (h (i.castLE bound)).1 *
        ‖FreeSurfaceEvolutionDiscreteHistory.dualDerivative p h f initial (i.castLE bound)‖ ^ 2
    apply Finset.sum_congr rfl
    intro i _
    rw [primary_history_dual_transport]
  · change (∑ i : Fin m, (h (i.castLE bound)).1 * f (i.castLE bound)
      (prP (prForm h f initial (i.castLE bound)))) =
      ∑ i : Fin m, (h (i.castLE bound)).1 * f (i.castLE bound)
        (prP (FreeSurfaceEvolutionDiscreteHistory.formState p h f initial (i.castLE bound)))
    apply Finset.sum_congr rfl
    intro i _
    rw [(primary_history_form_and_increment_transport p h f initial (i.castLE bound)).1]

theorem primary_energy_bound_is_the_generic_history_bound {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (initial : FreeSurfaceStateSpace.X p) (m : ℕ) (bound : m ≤ n) :
    ‖FreeSurfaceEvolutionDiscreteHistory.state p h f initial m bound‖ ^ 2 +
      FreeSurfaceEvolutionDiscreteHistory.incrementEnergy p h f initial m bound ≤
        ‖initial‖ ^ 2 + FreeSurfaceEvolutionDiscreteHistory.loadEnergy p h f m bound / 2 := by
  have estimate := energy_increment_bound prI prP prA prSelf prShifted h f initial m bound
  have sums := primary_history_preserves_all_energy_and_work_sums p h f initial m bound
  rw [primary_history_state_transport, sums.2.2.1, sums.2.1] at estimate
  exact estimate

end PrimaryContact

section PublicValueGuards

variable {W X V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (I : W →L[ℝ] X) (P : W →L[ℝ] V) (A : W →L[ℝ] StrongDual ℝ W)
  (self : ∀ w, A w w = ‖P w‖ ^ 2) (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
  {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ V) (initial : X)

example : state I P A self shifted h f initial 0 (Nat.zero_le n) = initial := rfl

example (m : ℕ) (bound : m + 1 ≤ n) : state I P A self shifted h f initial (m + 1) bound =
    stateStep I P A self shifted (h ⟨m, Nat.lt_of_succ_le bound⟩).1
      (h ⟨m, Nat.lt_of_succ_le bound⟩).2
      (state I P A self shifted h f initial m (Nat.le_of_succ_le bound))
      (f ⟨m, Nat.lt_of_succ_le bound⟩) := rfl

example (i : Fin n) : formState I P A self shifted h f initial i =
    resolvent I P A self shifted (h i).1 (h i).2 (state I P A self shifted h f initial i i.isLt.le) (f i) := rfl

example (i : Fin n) : increment I P A self shifted h f initial i =
    I (formState I P A self shifted h f initial i) - state I P A self shifted h f initial i i.isLt.le := rfl

example (i : Fin n) : dualDerivative I P A self shifted h f initial i =
    (h i).1⁻¹ • FreeSurfaceHilbertTimeRegularization.pivot I (increment I P A self shifted h f initial i) := rfl

example (m : ℕ) (bound : m ≤ n) : elapsed h m bound =
    ∑ i : Fin m, (h (i.castLE bound)).1 := rfl

example (m : ℕ) (bound : m ≤ n) : loadEnergy h f m bound =
    ∑ i : Fin m, (h (i.castLE bound)).1 * ‖f (i.castLE bound)‖ ^ 2 := rfl

example (m : ℕ) (bound : m ≤ n) : incrementEnergy I P A self shifted h f initial m bound =
    ∑ i : Fin m, ‖increment I P A self shifted h f initial (i.castLE bound)‖ ^ 2 := rfl

example (m : ℕ) (bound : m ≤ n) : velocityEnergy I P A self shifted h f initial m bound =
    ∑ i : Fin m, (h (i.castLE bound)).1 * ‖P (formState I P A self shifted h f initial (i.castLE bound))‖ ^ 2 := rfl

example (m : ℕ) (bound : m ≤ n) : formEnergy I P A self shifted h f initial m bound =
    ∑ i : Fin m, (h (i.castLE bound)).1 * ‖formState I P A self shifted h f initial (i.castLE bound)‖ ^ 2 := rfl

example (m : ℕ) (bound : m ≤ n) : dualEnergy I P A self shifted h f initial m bound =
    ∑ i : Fin m, (h (i.castLE bound)).1 * ‖dualDerivative I P A self shifted h f initial (i.castLE bound)‖ ^ 2 := rfl

example (m : ℕ) (bound : m ≤ n) : work I P A self shifted h f initial m bound =
    ∑ i : Fin m, (h (i.castLE bound)).1 * f (i.castLE bound)
      (P (formState I P A self shifted h f initial (i.castLE bound))) := rfl

example (x : ℝ) : scalarIdentity x = x := rfl

example (x : ℝ) : doubleInclusion x = 2 * x := rfl

example (q v : ℝ) : scalarDissipation q v = inner ℝ q v := rfl

example (q v : ℝ) : quadrupleDissipation q v = 4 * inner ℝ q v := rfl

example (r : ℝ) : axisInclusion r = r • WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

example (i : Fin 2) : orthogonalInitial i = ![(0 : ℝ), 1] i := rfl

example (i : Fin 2) : unequalSteps i = (![⟨1, by norm_num⟩, ⟨3, by norm_num⟩] : Fin 2 → {r : ℝ // 0 < r}) i := rfl

example (i : Fin 2) : oppositeLoads i = ![scalarDissipation 1, scalarDissipation (-1)] i := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions

noncomputable section
section PublicStatementGuards

open Navier.Semantics
open FreeSurfaceImplicitHilbertStep FreeSurfaceCellCertificate FreeSurfaceHilbertDiscreteHistory
open FreeSurfaceHilbertDiscreteHistoryRegressions
open scoped BigOperators RealInnerProductSpace

universe u_1 u_2 u_3

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [_inst_4 : CompleteSpace.{u_2} _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X),
      Eq.{max (u_1 + 1) (u_2 + 1)} (Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot.{u_1, u_2} _I)
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.pivot_eq_timePivot

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [_inst_4 : CompleteSpace.{u_2} _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X),
      Eq.{u_1 + 1} (Navier.Semantics.FreeSurfaceImplicitHilbertStep.gram.{u_1, u_2} _I)
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.gram_eq_timeFormPivot

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → (_k : Nat) → LE.le.{0} _k _n → _X :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Fin _n → _W :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X),
      Eq.{u_2 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
          (OfNat.ofNat.{0} (nat_lit 0)) (Nat.zero_le _n))
        _initial :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_zero

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_i : Fin _n),
      Eq.{u_2 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
          (HAdd.hAdd.{0, 0, 0} _i.val (OfNat.ofNat.{0} (nat_lit 1))) (Nat.succ_le_of_lt _i.isLt))
        (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_succ

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_i : Fin _n),
      Eq.{u_1 + 1}
        (HAdd.hAdd.{u_1, u_1, u_1}
          (HSMul.hSMul.{0, u_1, u_1} (Inv.inv.{0} (Subtype.val.{1} (_h _i)))
            (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I)
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                _i)))
          (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
              _i)))
        (HAdd.hAdd.{u_1, u_1, u_1}
          (HSMul.hSMul.{0, u_1, u_1} (Inv.inv.{0} (Subtype.val.{1} (_h _i)))
            (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I)
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i.val
                (LT.lt.le.{0} _i.isLt))))
          (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_3 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum.{u_1, u_3} _P) (_f _i))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState_spec

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Fin _n → _X :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Fin _n → StrongDual.{0, u_1} Real _W :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_i : Fin _n),
      Eq.{u_1 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i)
        (HSub.hSub.{u_1, u_1, u_1}
          (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_3 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum.{u_1, u_3} _P) (_f _i))
          (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
              _i))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative_balance

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_i : Fin _n),
      Eq.{u_1 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i)
        (HSMul.hSMul.{0, u_1, u_1} (Inv.inv.{0} (Subtype.val.{1} (_h _i)))
          (HSub.hSub.{u_1, u_1, u_1}
            (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I)
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                (HAdd.hAdd.{0, 0, 0} _i.val (OfNat.ofNat.{0} (nat_lit 1))) (Nat.succ_le_of_lt _i.isLt)))
            (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I)
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i.val
                (LT.lt.le.{0} _i.isLt))))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative_state_difference

example :
    {_n : Nat} →
      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed

example :
    {_V : Type u_3} →
      [_inst : NormedAddCommGroup.{u_3} _V] →
        [_inst_1 : InnerProductSpace.{0, u_3} Real _V] →
          {_n : Nat} →
            (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
              (Fin _n → StrongDual.{0, u_3} Real _V) → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.work

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_candidate : (_k : Nat) → LE.le.{0} _k _n → _X)
      (_forms : Fin _n → _W),
      Eq.{u_2 + 1} (_candidate (OfNat.ofNat.{0} (nat_lit 0)) (Nat.zero_le _n)) _initial →
        (∀ (_i : Fin _n),
            Eq.{u_1 + 1}
              (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventForm.{u_1, u_2} _I _A (Subtype.val.{1} (_h _i)))
                (_forms _i))
              (Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolventLoad.{u_1, u_2, u_3} _I _P (Subtype.val.{1} (_h _i))
                (_candidate _i.val (LT.lt.le.{0} _i.isLt)) (_f _i))) →
          (∀ (_i : Fin _n),
              Eq.{u_2 + 1} (_candidate (HAdd.hAdd.{0, 0, 0} _i.val (OfNat.ofNat.{0} (nat_lit 1))) (Nat.succ_le_of_lt _i.isLt))
                (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_forms _i))) →
            And
              (∀ (_k : Nat) (_bound : LE.le.{0} _k _n),
                Eq.{u_2 + 1} (_candidate _k _bound)
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _k
                    _bound))
              (∀ (_i : Fin _n),
                Eq.{u_1 + 1} (_forms _i)
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _i)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.candidate_unique

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HSub.hSub.{0, 0, 0}
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{u_2}
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
                    _bound))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
              _initial _m _bound))
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
              _initial _m _bound)))
        (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.work.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m _bound)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_identity

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_2}
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
                _bound))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _m _bound))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_increment_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HPow.hPow.{0, 0, 0}
          (Norm.norm.{u_2}
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
              _bound))
          (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_energy_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HPow.hPow.{0, 0, 0}
              (Norm.norm.{u_2}
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
                  _bound))
              (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
              _initial _m _bound))
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _m _bound))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_dissipation_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_initial : _X)
      (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HPow.hPow.{0, 0, 0}
              (Norm.norm.{u_2}
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h
                  (fun (_x : Fin _n) => OfNat.ofNat.{u_3} (nat_lit 0)) _initial _m _bound))
              (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h
              (fun (_x : Fin _n) => OfNat.ofNat.{u_3} (nat_lit 0)) _initial _m _bound))
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h
              (fun (_x : Fin _n) => OfNat.ofNat.{u_3} (nat_lit 0)) _initial _m _bound)))
        (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.homogeneous_energy

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, u_3} Real _V) (_initial _other : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{u_2 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h
          (fun (_i : Fin _n) => HSub.hSub.{u_3, u_3, u_3} (_f _i) (_g _i)) (HSub.hSub.{u_2, u_2, u_2} _initial _other) _m _bound)
        (HSub.hSub.{u_2, u_2, u_2}
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m _bound)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _g _other _m _bound)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_sub

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, u_3} Real _V) (_initial _other : _X) (_i : Fin _n),
      Eq.{u_1 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h
          (fun (_i : Fin _n) => HSub.hSub.{u_3, u_3, u_3} (_f _i) (_g _i)) (HSub.hSub.{u_2, u_2, u_2} _initial _other) _i)
        (HSub.hSub.{u_1, u_1, u_1}
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _g _other _i)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState_sub

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, u_3} Real _V) (_initial _other : _X) (_i : Fin _n),
      Eq.{u_2 + 1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h
          (fun (_i : Fin _n) => HSub.hSub.{u_3, u_3, u_3} (_f _i) (_g _i)) (HSub.hSub.{u_2, u_2, u_2} _initial _other) _i)
        (HSub.hSub.{u_2, u_2, u_2}
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _g _other _i)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment_sub

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, u_3} Real _V) (_initial _other : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_2}
              (HSub.hSub.{u_2, u_2, u_2}
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
                  _bound)
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _g _other _m
                  _bound)))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (Finset.sum.{0, 0} Finset.univ.{0} fun (_i : Fin _m) =>
            HPow.hPow.{0, 0, 0}
              (Norm.norm.{u_2}
                (HSub.hSub.{u_2, u_2, u_2}
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial (Fin.castLE _bound _i))
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _g _other
                    (Fin.castLE _bound _i))))
              (OfNat.ofNat.{0} (nat_lit 2))))
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (HSub.hSub.{u_2, u_2, u_2} _initial _other)) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0}
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h
              (fun (_i : Fin _n) => HSub.hSub.{u_3, u_3, u_3} (_f _i) (_g _i)) _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.comparison_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial _other : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (Norm.norm.{u_2}
          (HSub.hSub.{u_2, u_2, u_2}
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
              _bound)
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _other _m
              _bound)))
        (Norm.norm.{u_2} (HSub.hSub.{u_2, u_2, u_2} _initial _other)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.same_load_contraction

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
          _bound)
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound))
          (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _m _bound)
            (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
              (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound)
                (OfNat.ofNat.{0} (nat_lit 2)))))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.full_form_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
          _bound)
        (HAdd.hAdd.{0, 0, 0}
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{max u_1 u_3} _P) (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _A) (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
              _bound))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dual_derivative_form_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _m
          _bound)
        (HAdd.hAdd.{0, 0, 0}
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{max u_1 u_3} _P) (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _A) (OfNat.ofNat.{0} (nat_lit 2))))
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound))
              (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _m _bound)
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                  (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _m _bound)
                    (OfNat.ofNat.{0} (nat_lit 2)))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dual_derivative_bound

example :
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) Real Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity

example :
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) Real Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion

example :
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) Real (StrongDual.{0, 0} Real Real) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation

example :
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) Real (StrongDual.{0, 0} Real Real) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadrupleDissipation

example :
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) Real Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion

example :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial

example :
    ∀ (_w : Real),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1}
          (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation _w) _w)
        (HPow.hPow.{0, 0, 0}
          (Norm.norm.{0}
            (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity _w))
          (OfNat.ofNat.{0} (nat_lit 2))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self

example :
    ∀ {_X : Type u_1} [_inst : NormedAddCommGroup.{u_1} _X] [_inst_1 : NormedSpace.{0, u_1} Real _X]
      (_I : ContinuousLinearMap.{0, 0, 0, u_1} (RingHom.id.{0} Real) Real _X) (_w : Real),
      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _w) (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity _w))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} (DFunLike.coe.{u_1 + 1, 1, u_1 + 1} _I _w)) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted

example :
    ∀ (_w : Real),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1}
          (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadrupleDissipation _w) _w)
        (HPow.hPow.{0, 0, 0}
          (Norm.norm.{0}
            (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion _w))
          (OfNat.ofNat.{0} (nat_lit 2))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_self

example :
    ∀ (_w : Real),
      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _w) (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion _w))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity _w))
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_shifted

example :
    ∀ (_q : Real),
      Eq.{1}
        (Norm.norm.{0}
          (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation _q))
        (Norm.norm.{0} _q) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_dual_norm

example :
    Eq.{1} (Norm.norm.{0} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion)
      (OfNat.ofNat.{0} (nat_lit 2)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion_norm

example :
    And
      (Eq.{1}
        (DFunLike.coe.{1, 1, 1}
          (Navier.Semantics.FreeSurfaceImplicitHilbertStep.pivot.{0, 0}
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial)
        (OfNat.ofNat.{0} (nat_lit 0)))
      (And
        (Eq.{1}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial)
            (OfNat.ofNat.{0} (nat_lit 2)))
          (OfNat.ofNat.{0} (nat_lit 1)))
        (Not
          (Function.Surjective.{1, 1}
            (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axis_pivot_kills_orthogonal_initial

example :
    ∀ (_h : Real) (_positive : LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _h) (_x _q : Real),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent.{0, 0, 0}
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
          _h _positive _x
          (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation _q))
        (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} _x (HMul.hMul.{0, 0, 0} _h _q))
          (HAdd.hAdd.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 1)) _h)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_resolvent_formula

example :
    ∀ (_h : Real) (_positive : LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _h) (_x _q : Real),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent.{0, 0, 0}
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion)
          _h _positive _x
          (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation _q))
        (HDiv.hDiv.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real) _x) (HMul.hMul.{0, 0, 0} _h _q))
          (HAdd.hAdd.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 4)) _h)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_resolvent_formula

example :
    ∀ (_h : Real) (_positive : LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _h) (_q : Real),
      And
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent.{0, 0, 0}
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadrupleDissipation
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_self
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_shifted _h _positive
            (HMul.hMul.{0, 0, 0} (Neg.neg.{0} _h) (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real) _q))
            (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation _q))
          (OfNat.ofNat.{0} (nat_lit 0)))
        (Eq.{1}
          (DFunLike.coe.{1, 1, 1}
            (Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum.{0, 0}
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion)
            (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation _q))
          (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real) _q))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_projection_cancelled_first_form

example :
    ∀ (_h : Real) (_positive : LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _h),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceImplicitHilbertStep.resolvent.{0, 0, 0}
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
          _h _positive Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial
          (OfNat.ofNat.{0} (nat_lit 0)))
        (OfNat.ofNat.{0} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axis_resolvent_discards_unrepresented_mass

example :
    Fin (OfNat.ofNat.{0} (nat_lit 2)) → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps

example :
    Fin (OfNat.ofNat.{0} (nat_lit 2)) → StrongDual.{0, 0} Real Real :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads

example :
    (FreeSurfaceHilbertDiscreteHistory.formState scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unequalSteps oppositeLoads 1 0 = 1 ∧
          (FreeSurfaceHilbertDiscreteHistory.state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unequalSteps oppositeLoads 1 1 (by omega) = 1 ∧
          (FreeSurfaceHilbertDiscreteHistory.formState scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unequalSteps oppositeLoads 1 1 = -1 / 2 ∧
          (FreeSurfaceHilbertDiscreteHistory.state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unequalSteps oppositeLoads 1 2 (by omega) = -1 / 2 :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequal_two_steps_with_opposite_signed_loads

example :
    incrementEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
            (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 9 / 4 ∧
          velocityEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
            (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 7 / 4 ∧
          work scalarIdentity scalarIdentity scalarDissipation scalar_self
            (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) = 5 / 2 ∧
          loadEnergy unequalSteps oppositeLoads 2 (by omega) = 4 ∧
          elapsed unequalSteps 2 (by omega) = 4 ∧
          ‖(FreeSurfaceHilbertDiscreteHistory.state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unequalSteps oppositeLoads 1 2 (by omega)‖ ^ 2 +
            incrementEnergy scalarIdentity scalarIdentity scalarDissipation scalar_self
              (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 (by omega) ≤ 3 :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequal_signed_energy_and_half_load_budget

example :
    ‖doubleInclusion‖ = 2 ∧
          state doubleInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 (by omega) = 6 / 5 ∧
          formState doubleInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 1 = -3 / 35 ∧
          state doubleInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted doubleInclusion) unequalSteps oppositeLoads 1 2 (by omega) = -6 / 35 :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.noncontractive_inclusion_keeps_actual_successive_calls

example :
    ∀ (h : {r : ℝ // 0 < r}) (q : ℝ),
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
        let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => scalarDissipation q
        let initial := -h.1 * (2 * q)
        formState scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
            quadruple_shifted steps loads initial 0 = 0 ∧
          formEnergy scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
            quadruple_shifted steps loads initial 1 (by omega) = 0 ∧
          dualEnergy scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
            quadruple_shifted steps loads initial 1 (by omega) = 4 * h.1 * ‖q‖ ^ 2 ∧
          loadEnergy steps loads 1 (by omega) = h.1 * ‖q‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_projection_history_has_no_form_energy

example :
    ∀ (h : {r : ℝ // 0 < r}) (q : ℝ) (nonzero : q ≠ 0),
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
        let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => scalarDissipation q
        let initial := -h.1 * (2 * q)
        scalarDissipation q ≠ 0 ∧
          ¬(dualEnergy scalarIdentity doubleInclusion quadrupleDissipation quadruple_self
              quadruple_shifted steps loads initial 1 (by omega) ≤ 2 * loadEnergy steps loads 1 (by omega) +
            2 * ‖quadrupleDissipation‖ ^ 2 * formEnergy scalarIdentity doubleInclusion
              quadrupleDissipation quadruple_self quadruple_shifted steps loads initial 1 (by omega)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unit_projection_coefficient_fails_without_form_energy

example :
    ∀ (h : {r : ℝ // 0 < r}),
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
        let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => 0
        formState axisInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = 0 ∧
          state axisInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted axisInclusion) steps loads orthogonalInitial 1 (by omega) = 0 ∧
          increment axisInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = -orthogonalInitial ∧
          incrementEnergy axisInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted axisInclusion) steps loads orthogonalInitial 1 (by omega) = 1 ∧
          dualDerivative axisInclusion scalarIdentity scalarDissipation scalar_self
            (scalar_shifted axisInclusion) steps loads orthogonalInitial 0 = 0 :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.nonsurjective_first_history_retains_the_mass_increment

example :
    ∀ {W X V : Type*}
      [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    ∀ (I : W →L[ℝ] X) (P : W →L[ℝ] V)
        (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
        (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
        (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ V) (initial : X),
    state I P A self shifted h f initial 0 (by omega) = initial ∧
          elapsed h 0 (by omega) = 0 ∧ loadEnergy h f 0 (by omega) = 0 ∧
          incrementEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
          velocityEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
          formEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
          dualEnergy I P A self shifted h f initial 0 (by omega) = 0 ∧
          work I P A self shifted h f initial 0 (by omega) = 0 :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.zero_steps_keep_arbitrary_initial_only

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_w : Navier.Semantics.FreeSurfaceStateSpace.W _p),
      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _w) (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p) _w))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) _w))
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{0, 0, 0}
          (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
          (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p) (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _m _bound)
        (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state _p _h _f _initial _m _bound) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_state_transport

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_i : Fin _n),
      And
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{0, 0, 0}
            (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
            (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p) (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
            (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _i)
          (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState _p _h _f _initial _i))
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{0, 0, 0}
            (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
            (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p) (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
            (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _i)
          (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment _p _h _f _initial _i)) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_form_and_increment_transport

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_i : Fin _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative.{0, 0, 0}
          (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
          (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p) (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _i)
        (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative _p _h _f _initial _i) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_dual_transport

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_m : Nat) (_bound : LE.le.{0} _m _n),
      And
        (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _m _bound)
          (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.elapsed _h _m _bound))
        (And
          (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{0} _h _f _m _bound)
            (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.loadEnergy _p _h _f _m _bound))
          (And
            (Eq.{1}
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy.{0, 0, 0}
                (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _m _bound)
              (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.incrementEnergy _p _h _f _initial _m _bound))
            (And
              (Eq.{1}
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy.{0, 0, 0}
                  (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _m _bound)
                (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.velocityEnergy _p _h _f _initial _m _bound))
              (And
                (Eq.{1}
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy.{0, 0, 0}
                    (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                    (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                    (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                    (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                    (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _m _bound)
                  (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formEnergy _p _h _f _initial _m _bound))
                (And
                  (Eq.{1}
                    (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy.{0, 0, 0}
                      (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                      (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                      (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                      (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                      (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _m _bound)
                    (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualEnergy _p _h _f _initial _m _bound))
                  (Eq.{1}
                    (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.work.{0, 0, 0}
                      (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                      (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                      (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                      (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                      (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _m _bound)
                    (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.work _p _h _f _initial _m _bound))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_preserves_all_energy_and_work_sums

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state _p _h _f _initial _m _bound))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.incrementEnergy _p _h _f _initial _m _bound))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.loadEnergy _p _h _f _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_energy_bound_is_the_generic_history_bound

end PublicStatementGuards

section ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.pivot_eq_timePivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.pivot_eq_timePivot

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.gram_eq_timeFormPivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.gram_eq_timeFormPivot

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_zero

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_succ

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState_spec

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative_balance

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative_state_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative_state_difference

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.incrementEnergy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.velocityEnergy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.work

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.candidate_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.candidate_unique

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_increment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_increment_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_dissipation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.energy_dissipation_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.homogeneous_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.homogeneous_energy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state_sub

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState_sub

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment_sub

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.comparison_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.same_load_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.same_load_contraction

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.full_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.full_form_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dual_derivative_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dual_derivative_form_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dual_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dual_derivative_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadrupleDissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadrupleDissipation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_self

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.quadruple_shifted

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_dual_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_dual_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axis_pivot_kills_orthogonal_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axis_pivot_kills_orthogonal_initial

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_resolvent_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_resolvent_formula

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_resolvent_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_resolvent_formula

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_projection_cancelled_first_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_projection_cancelled_first_form

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axis_resolvent_discards_unrepresented_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axis_resolvent_discards_unrepresented_mass

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequal_two_steps_with_opposite_signed_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequal_two_steps_with_opposite_signed_loads

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequal_signed_energy_and_half_load_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequal_signed_energy_and_half_load_budget

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.noncontractive_inclusion_keeps_actual_successive_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.noncontractive_inclusion_keeps_actual_successive_calls

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_projection_history_has_no_form_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubled_projection_history_has_no_form_energy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unit_projection_coefficient_fails_without_form_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unit_projection_coefficient_fails_without_form_energy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.nonsurjective_first_history_retains_the_mass_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.nonsurjective_first_history_retains_the_mass_increment

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.zero_steps_keep_arbitrary_initial_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.zero_steps_keep_arbitrary_initial_only

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_state_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_state_transport

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_form_and_increment_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_form_and_increment_transport

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_dual_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_dual_transport

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_preserves_all_energy_and_work_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_history_preserves_all_energy_and_work_sums

/-- info: 'Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_energy_bound_is_the_generic_history_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_energy_bound_is_the_generic_history_bound

end ExactPublicAxiomGuards
end
