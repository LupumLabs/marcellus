import Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory
import Navier.Semantics.FreeSurfaceEvolutionResolventRegressions

/-! Finite calls, variable weights and the initial form-range obstruction. -/

namespace Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions

open FreeSurfacePhysical FreeSurfaceCellCertificate FreeSurfaceHilbert FreeSurfaceHilbertRegressions
  FreeSurfaceStateSpace FreeSurfaceTimeRegularization FreeSurfaceSourceReconstruction
  FreeSurfaceEvolutionResolvent FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceEvolutionDiscreteHistory
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem empty_history_keeps_only_initial_state (p : Point) (initial : X p)
    (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ (V p)) :
    state p h f initial 0 (by omega) = initial ∧ elapsed h 0 (by omega) = 0 ∧
      loadEnergy p h f 0 (by omega) = 0 ∧ incrementEnergy p h f initial 0 (by omega) = 0 ∧
      formEnergy p h f initial 0 (by omega) = 0 ∧ dualEnergy p h f initial 0 (by omega) = 0 := by
  simp [state, elapsed, loadEnergy, incrementEnergy, formEnergy, dualEnergy]

theorem one_step_is_actual_resolvent (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) (initial : X p) :
    formState p (fun _ : Fin 1 => h) (fun _ => f) initial 0 = resolvent p h.1 h.2 initial f ∧
      state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) = stateStep p h.1 h.2 initial f :=
  ⟨rfl, rfl⟩

theorem two_steps_are_successive_actual_calls (p : Point) (first second : {r : ℝ // 0 < r})
    (loadFirst loadSecond : StrongDual ℝ (V p)) (initial : X p) :
    state p ![first, second] ![loadFirst, loadSecond] initial 2 (by omega) =
      stateStep p second.1 second.2 (stateStep p first.1 first.2 initial loadFirst) loadSecond := rfl

theorem unequal_two_step_load_weights (p : Point) (f : Fin 2 → StrongDual ℝ (V p)) :
    loadEnergy p ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩] f 2 (by omega) = ‖f 0‖ ^ 2 + 3 * ‖f 1‖ ^ 2 := by
  change (∑ i : Fin 2, ((![⟨1, by norm_num⟩, ⟨3, by norm_num⟩] : Fin 2 → {r : ℝ // 0 < r}) i).1 * ‖f i‖ ^ 2) = _
  rw [Fin.sum_univ_two]
  norm_num

theorem unequal_two_step_forcing_comparison (p : Point) (f g : Fin 2 → StrongDual ℝ (V p))
    (initial other : X p) :
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    ‖state p h f initial 2 (by omega) - state p h g other 2 (by omega)‖ ^ 2 +
      (∑ i : Fin 2, ‖increment p h f initial i - increment p h g other i‖ ^ 2) ≤
      ‖initial - other‖ ^ 2 + (‖f 0 - g 0‖ ^ 2 + 3 * ‖f 1 - g 1‖ ^ 2) / 2 := by
  intro h
  have comparison := comparison_bound p h f g initial other 2 (by omega)
  rw [show loadEnergy p h (fun i => f i - g i) 2 (by omega) =
    ‖f 0 - g 0‖ ^ 2 + 3 * ‖f 1 - g 1‖ ^ 2 from unequal_two_step_load_weights p _] at comparison
  exact comparison

theorem unequal_two_step_same_load_contracts (p : Point) (f : Fin 2 → StrongDual ℝ (V p))
    (initial other : X p) :
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    ‖state p h f initial 2 (by omega) - state p h f other 2 (by omega)‖ ≤ ‖initial - other‖ := by
  intro h
  exact same_load_contraction p h f initial other 2 (by omega)

private theorem nominal_signed_size : ‖encodeState nominalPoint 0 signedHeight‖ ^ 2 = 4 := by
  rw [encodeState_norm_sq, norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num [nominalPoint, kappa, signedHeight]

theorem signed_physical_equilibrium_all_variable_prefixes {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) :
    normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight) ≠ 0 ∧
      ∀ m bound,
        physicalHeight nominalPoint (state nominalPoint h
          (fun _ => normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))
          (encodeState nominalPoint 0 signedHeight) m bound) = signedHeight ∧
        ‖state nominalPoint h
          (fun _ => normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))
          (encodeState nominalPoint 0 signedHeight) m bound‖ ^ 2 = 4 := by
  have fixed : ∀ m bound, state nominalPoint h
      (fun _ => normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))
      (encodeState nominalPoint 0 signedHeight) m bound = encodeState nominalPoint 0 signedHeight := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro bound
      let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
      change stateStep nominalPoint (h i).1 (h i).2
        (state nominalPoint h _ _ m (Nat.le_of_succ_le bound)) _ = _
      rw [ih (Nat.le_of_succ_le bound)]
      exact (physical_equilibrium_step nominalPoint (h i).1 (h i).2 signedHeight).2
  refine ⟨(signed_joint_physical_load_is_nonzero nominalPoint).1, fun m bound => ?_⟩
  rw [fixed m bound]
  exact ⟨encodeState_physicalHeight _ _ _, nominal_signed_size⟩

theorem signed_unforced_two_step_factor_two :
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    let initial := encodeState nominalPoint 0 signedHeight
    ‖state nominalPoint h (fun _ => 0) initial 2 (by omega)‖ ^ 2 +
      incrementEnergy nominalPoint h (fun _ => 0) initial 2 (by omega) +
      2 * velocityEnergy nominalPoint h (fun _ => 0) initial 2 (by omega) = 4 := by
  intro h initial
  rw [homogeneous_energy, nominal_signed_size]

theorem first_affine_segment_has_no_form_representative (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) :
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∀ theta : ℝ, 0 ≤ theta → theta < 1 → ∀ w : W p,
        stateInclusion p w ≠ (1 - theta) • initial + theta •
          state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) := by
  have proper := stateInclusion_not_surjective p
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  refine ⟨initial, outside, fun theta _ upper w represented => ?_⟩
  change stateInclusion p w = (1 - theta) • initial + theta •
    stateInclusion p (formState p (fun _ : Fin 1 => h) (fun _ => f) initial 0) at represented
  have coefficient : 1 - theta ≠ 0 := (sub_pos.mpr upper).ne'
  have recovered : stateInclusion p ((1 - theta)⁻¹ •
      (w - theta • formState p (fun _ : Fin 1 => h) (fun _ => f) initial 0)) = initial := by
    rw [map_smul, map_sub, map_smul, represented, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ coefficient, one_smul]
  exact outside _ recovered

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p),
    (k : ℕ) → k ≤ n → X p :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    W p :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p),
    state p h f initial 0 (Nat.zero_le n) = initial :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_zero

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    state p h f initial (i + 1) (Nat.succ_le_of_lt i.isLt) = stateInclusion p (formState p h f initial i) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_succ

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    (h i).1⁻¹ • formPivot p (formState p h f initial i) + coupledForm p (formState p h f initial i) =
      (h i).1⁻¹ • pivot p (state p h f initial i i.isLt.le) + momentumInsert p (f i) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState_spec

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    X p :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    dualDerivative p h f initial i = momentumInsert p (f i) - coupledForm p (formState p h f initial i) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative_balance

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (i : Fin n),
    dualDerivative p h f initial i = (h i).1⁻¹ •
      (pivot p (state p h f initial (i + 1) (Nat.succ_le_of_lt i.isLt)) -
        pivot p (state p h f initial i i.isLt.le)) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative_state_difference

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.elapsed

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.loadEnergy

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.incrementEnergy

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.velocityEnergy

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formEnergy

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualEnergy

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.work

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p)
    (candidate : (k : ℕ) → k ≤ n → X p) (forms : Fin n → W p)
    (atZero : candidate 0 (Nat.zero_le n) = initial)
    (equations : ∀ i : Fin n, resolventForm p (h i).1 (forms i) =
      resolventLoad p (h i).1 (candidate i i.isLt.le) (f i))
    (updates : ∀ i : Fin n, candidate (i + 1) (Nat.succ_le_of_lt i.isLt) = stateInclusion p (forms i)),
    (∀ k bound, candidate k bound = state p h f initial k bound) ∧
      (∀ i, forms i = formState p h f initial i) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.candidate_unique

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h f initial m bound‖ ^ 2 - ‖initial‖ ^ 2 + incrementEnergy p h f initial m bound +
      2 * velocityEnergy p h f initial m bound = 2 * work p h f initial m bound :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_identity

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h f initial m bound‖ ^ 2 + incrementEnergy p h f initial m bound ≤
      ‖initial‖ ^ 2 + loadEnergy p h f m bound / 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_increment_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h f initial m bound‖ ^ 2 ≤ ‖initial‖ ^ 2 + loadEnergy p h f m bound / 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_energy_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h f initial m bound‖ ^ 2 + incrementEnergy p h f initial m bound +
      velocityEnergy p h f initial m bound ≤ ‖initial‖ ^ 2 + loadEnergy p h f m bound :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_dissipation_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (initial : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h (fun _ => 0) initial m bound‖ ^ 2 +
      incrementEnergy p h (fun _ => 0) initial m bound +
      2 * velocityEnergy p h (fun _ => 0) initial m bound = ‖initial‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.homogeneous_energy

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (m : ℕ) (bound : m ≤ n),
    state p h (fun i => f i - g i) (initial - other) m bound =
      state p h f initial m bound - state p h g other m bound :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_sub

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (i : Fin n),
    formState p h (fun i => f i - g i) (initial - other) i =
      formState p h f initial i - formState p h g other i :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState_sub

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (i : Fin n),
    increment p h (fun i => f i - g i) (initial - other) i =
      increment p h f initial i - increment p h g other i :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment_sub

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p)) (initial other : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h f initial m bound - state p h g other m bound‖ ^ 2 +
      (∑ i : Fin m, ‖increment p h f initial (i.castLE bound) -
        increment p h g other (i.castLE bound)‖ ^ 2) ≤
      ‖initial - other‖ ^ 2 + loadEnergy p h (fun i => f i - g i) m bound / 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.comparison_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial other : X p) (m : ℕ) (bound : m ≤ n),
    ‖state p h f initial m bound - state p h f other m bound‖ ≤ ‖initial - other‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.same_load_contraction

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    formEnergy p h f initial m bound ≤ ‖initial‖ ^ 2 + loadEnergy p h f m bound +
      elapsed h m bound * (‖initial‖ ^ 2 + loadEnergy p h f m bound / 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.full_form_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (m : ℕ) (bound : m ≤ n),
    dualEnergy p h f initial m bound ≤ 2 * loadEnergy p h f m bound +
      2 * ‖coupledForm p‖ ^ 2 * (‖initial‖ ^ 2 + loadEnergy p h f m bound +
        elapsed h m bound * (‖initial‖ ^ 2 + loadEnergy p h f m bound / 2)) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dual_derivative_bound

example : ∀ (p : Point) (initial : X p)
    (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ (V p)),
    state p h f initial 0 (by omega) = initial ∧ elapsed h 0 (by omega) = 0 ∧
      loadEnergy p h f 0 (by omega) = 0 ∧ incrementEnergy p h f initial 0 (by omega) = 0 ∧
      formEnergy p h f initial 0 (by omega) = 0 ∧ dualEnergy p h f initial 0 (by omega) = 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.empty_history_keeps_only_initial_state

example : ∀ (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) (initial : X p),
    formState p (fun _ : Fin 1 => h) (fun _ => f) initial 0 = resolvent p h.1 h.2 initial f ∧
      state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) = stateStep p h.1 h.2 initial f :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.one_step_is_actual_resolvent

example : ∀ (p : Point) (first second : {r : ℝ // 0 < r})
    (loadFirst loadSecond : StrongDual ℝ (V p)) (initial : X p),
    state p ![first, second] ![loadFirst, loadSecond] initial 2 (by omega) =
      stateStep p second.1 second.2 (stateStep p first.1 first.2 initial loadFirst) loadSecond :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.two_steps_are_successive_actual_calls

example : ∀ (p : Point) (f : Fin 2 → StrongDual ℝ (V p)),
    loadEnergy p ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩] f 2 (by omega) = ‖f 0‖ ^ 2 + 3 * ‖f 1‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_load_weights

example : ∀ (p : Point) (f g : Fin 2 → StrongDual ℝ (V p))
    (initial other : X p),
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    ‖state p h f initial 2 (by omega) - state p h g other 2 (by omega)‖ ^ 2 +
      (∑ i : Fin 2, ‖increment p h f initial i - increment p h g other i‖ ^ 2) ≤
      ‖initial - other‖ ^ 2 + (‖f 0 - g 0‖ ^ 2 + 3 * ‖f 1 - g 1‖ ^ 2) / 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_forcing_comparison

example : ∀ (p : Point) (f : Fin 2 → StrongDual ℝ (V p))
    (initial other : X p),
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    ‖state p h f initial 2 (by omega) - state p h f other 2 (by omega)‖ ≤ ‖initial - other‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_same_load_contracts

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}),
    normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight) ≠ 0 ∧
      ∀ m bound,
        physicalHeight nominalPoint (state nominalPoint h
          (fun _ => normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))
          (encodeState nominalPoint 0 signedHeight) m bound) = signedHeight ∧
        ‖state nominalPoint h
          (fun _ => normalForceDual nominalPoint (kappa nominalPoint.1 • signedHeight))
          (encodeState nominalPoint 0 signedHeight) m bound‖ ^ 2 = 4 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.signed_physical_equilibrium_all_variable_prefixes

example : let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    let initial := encodeState nominalPoint 0 signedHeight
    ‖state nominalPoint h (fun _ => 0) initial 2 (by omega)‖ ^ 2 +
      incrementEnergy nominalPoint h (fun _ => 0) initial 2 (by omega) +
      2 * velocityEnergy nominalPoint h (fun _ => 0) initial 2 (by omega) = 4 :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.signed_unforced_two_step_factor_two

example : ∀ (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)),
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∀ theta : ℝ, 0 ≤ theta → theta < 1 → ∀ w : W p,
        stateInclusion p w ≠ (1 - theta) • initial + theta •
          state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) :=
  @Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.first_affine_segment_has_no_form_representative

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_zero

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_succ

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState_spec

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative_balance

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative_state_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualDerivative_state_difference

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.elapsed

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.loadEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.loadEnergy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.incrementEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.incrementEnergy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.velocityEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.velocityEnergy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formEnergy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dualEnergy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.work

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.candidate_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.candidate_unique

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_increment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_increment_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_dissipation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.energy_dissipation_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.homogeneous_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.homogeneous_energy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state_sub

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.formState_sub

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment_sub

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.comparison_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.same_load_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.same_load_contraction

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.full_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.full_form_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dual_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.dual_derivative_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.empty_history_keeps_only_initial_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.empty_history_keeps_only_initial_state

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.one_step_is_actual_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.one_step_is_actual_resolvent

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.two_steps_are_successive_actual_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.two_steps_are_successive_actual_calls

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_load_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_load_weights

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_forcing_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_forcing_comparison

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_same_load_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.unequal_two_step_same_load_contracts

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.signed_physical_equilibrium_all_variable_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.signed_physical_equilibrium_all_variable_prefixes

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.signed_unforced_two_step_factor_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.signed_unforced_two_step_factor_two

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.first_affine_segment_has_no_form_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions.first_affine_segment_has_no_form_representative
