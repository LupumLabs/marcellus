import Navier.Semantics.FreeSurfaceModeEvolutionHistory
import Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions
import Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions

/-! Actual modal calls, both signed phases and forced histories at nonunit restoring weights. -/

namespace Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions

open Set MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpaceRegressions
  FreeSurfaceModeWeakEnergyRegressions FreeSurfaceModeEvolutionHistory
open FreeSurfaceHilbertDiscreteHistoryRegressions (unequalSteps)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertTimeReconstruction (finish mesh)
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem stationary_nodes (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (m : ℕ) (bound : m ≤ n) :
    state p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound = stationaryState p k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
    change state p k h (fun _ => balancedLoad p k) (stationaryState p k) (i + 1) _ = _
    rw [state_succ, ih i.isLt.le, balanced_state_is_resolvent_fixed_point]

private theorem stationary_forms (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (i : Fin n) :
    formState p k h (fun _ => balancedLoad p k) (stationaryState p k) i = stationaryForm p k := by
  rw [formState_resolvent, stationary_nodes]
  symm
  apply FreeSurfaceModeResolvent.resolvent_unique p k (h i).1 (h i).2
  have included : stateInclusion p k (stationaryForm p k) = stationaryState p k := by
    rw [stationaryForm, stationaryState, stateInclusion_encodeForm]
  rw [included, stationary_form_balances_actual_operator]

theorem balanced_histories_keep_every_actual_state_form_and_residual (p : Point) (k : Frequency)
    {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) :
    (∀ m bound, state p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound =
      stationaryState p k) ∧
      (∀ i, formState p k h (fun _ => balancedLoad p k) (stationaryState p k) i = stationaryForm p k) ∧
      (∀ i, increment p k h (fun _ => balancedLoad p k) (stationaryState p k) i = 0) ∧
      (∀ i, dualDerivative p k h (fun _ => balancedLoad p k) (stationaryState p k) i = 0) := by
  refine ⟨stationary_nodes p k h, stationary_forms p k h, ?_, ?_⟩
  · intro i
    change stateInclusion p k (formState p k h (fun _ => balancedLoad p k) (stationaryState p k) i) -
      state p k h (fun _ => balancedLoad p k) (stationaryState p k) i i.isLt.le = 0
    rw [stationary_forms, stationary_nodes, stationaryForm, stationaryState, stateInclusion_encodeForm,
      sub_self]
  · intro i
    rw [dualDerivative_balance, stationary_forms, stationary_form_balances_actual_operator, sub_self]

theorem two_unequal_modal_steps_are_successive_committed_calls (p : Point) (k : Frequency)
    (f g : StrongDual ℝ (V p k)) (initial : X p k) :
    state p k unequalSteps ![f, g] initial 2 (by omega) =
      FreeSurfaceModeResolvent.stateStep p k 3 (by norm_num)
        (FreeSurfaceModeResolvent.stateStep p k 1 (by norm_num) initial f) g := by
  have first : state p k unequalSteps ![f, g] initial 1 (by omega) =
      FreeSurfaceModeResolvent.stateStep p k 1 (by norm_num) initial f :=
    state_succ p k unequalSteps ![f, g] initial 0
  have second : state p k unequalSteps ![f, g] initial 2 (by omega) =
      FreeSurfaceModeResolvent.stateStep p k 3 (by norm_num)
        (state p k unequalSteps ![f, g] initial 1 (by omega)) g :=
    state_succ p k unequalSteps ![f, g] initial 1
  rw [second, first]

theorem unequal_balanced_history_has_positive_work_and_dissipation (p : Point) (k : Frequency) :
    work p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) 2 (by omega) =
        4 * ‖transverseVelocity p k‖ ^ 2 ∧
      velocityEnergy p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) 2 (by omega) =
        4 * ‖transverseVelocity p k‖ ^ 2 ∧
      0 < work p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) 2 (by omega) ∧
      balancedLoad p k ≠ 0 := by
  have works : work p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k)
      2 (by omega) = 4 * ‖transverseVelocity p k‖ ^ 2 := by
    change (∑ i : Fin 2, (unequalSteps i).1 * balancedLoad p k
      (formVelocity p k (formState p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) i))) = _
    rw [Fin.sum_univ_two, stationary_forms, stationary_forms]
    simp only [stationaryForm, encodeForm_velocity, (balanced_work_is_positive_dissipation p k).1]
    change (1 : ℝ) * ‖transverseVelocity p k‖ ^ 2 + 3 * ‖transverseVelocity p k‖ ^ 2 = _
    ring
  have velocities : velocityEnergy p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k)
      2 (by omega) = 4 * ‖transverseVelocity p k‖ ^ 2 := by
    rw [velocityEnergy_eq, Fin.sum_univ_two, stationary_forms, stationary_forms]
    simp only [stationaryForm, encodeForm_velocity]
    change (1 : ℝ) * ‖transverseVelocity p k‖ ^ 2 + 3 * ‖transverseVelocity p k‖ ^ 2 = _
    ring
  refine ⟨works, velocities, ?_, (balanced_work_is_positive_dissipation p k).2.2⟩
  rw [works]
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr (transverseVelocity_ne_zero p k)))

theorem diagonal_and_double_histories_retain_signed_phases_and_restoring_weights :
    restoringWeight nominalPoint diagonal = 3 ∧ restoringWeight nominalPoint doubleX = 5 ∧
      (physicalHeight nominalPoint diagonal (state nominalPoint diagonal unequalSteps
        (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega))) 0 = 1 ∧
      (physicalHeight nominalPoint diagonal (state nominalPoint diagonal unequalSteps
        (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega))) 1 = -1 ∧
      stateNormSq nominalPoint diagonal
        (velocity nominalPoint diagonal (state nominalPoint diagonal unequalSteps
          (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega)))
        (physicalHeight nominalPoint diagonal (state nominalPoint diagonal unequalSteps
          (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega))) =
          ‖inclusion nominalPoint diagonal (transverseVelocity nominalPoint diagonal)‖ ^ 2 + 6 ∧
      stateNormSq nominalPoint doubleX
        (velocity nominalPoint doubleX (state nominalPoint doubleX unequalSteps
          (fun _ => balancedLoad nominalPoint doubleX) (stationaryState nominalPoint doubleX) 2 (by omega)))
        (physicalHeight nominalPoint doubleX (state nominalPoint doubleX unequalSteps
          (fun _ => balancedLoad nominalPoint doubleX) (stationaryState nominalPoint doubleX) 2 (by omega))) =
          ‖inclusion nominalPoint doubleX (transverseVelocity nominalPoint doubleX)‖ ^ 2 + 10 := by
  simp only [stationary_nodes]
  refine ⟨signed_diagonal_has_weight_three_and_positive_work.1,
    signed_double_has_weight_five_and_positive_work.1, ?_, ?_,
    signed_diagonal_has_weight_three_and_positive_work.2.2.1,
    signed_double_has_weight_five_and_positive_work.2.2.1⟩
  · rw [stationaryState, encodeState_physicalHeight]
    rfl
  · rw [stationaryState, encodeState_physicalHeight]
    rfl

theorem modal_step_function_is_the_actual_weak_energy_rhs (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k))
    (initial : X p k) (a t : ℝ) :
    stepDual p k h f initial a t = momentumInsert p k (stepLoad p k h f a t) -
      coupledForm p k (rightForm p k h f initial a t) ∧
      stepDual p k h f initial a t = FreeSurfaceModeWeakEnergy.evolutionRhs p k
        (stepLoad p k h f a) (rightForm p k h f initial a) t := by
  exact ⟨step_balance p k h f initial a t, step_balance p k h f initial a t⟩

theorem balanced_modal_reconstruction_has_zero_integrated_mismatch
    (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) :
    (∫ t, ‖affineState p k h (fun _ => balancedLoad p k) (stationaryState p k) a t -
      stateInclusion p k (rightForm p k h (fun _ => balancedLoad p k) (stationaryState p k) a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) = 0 := by
  rw [mismatch_quadrature]
  have jumps := (balanced_histories_keep_every_actual_state_form_and_residual p k h).2.2.1
  simp only [jumps, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero]

theorem balanced_finite_history_satisfies_the_actual_physical_energy_identity
    (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (m : ℕ) (bound : m ≤ n) :
    stateNormSq p k
        (velocity p k (state p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound))
        (physicalHeight p k (state p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound)) =
          stateNormSq p k (velocity p k (stationaryState p k)) (physicalHeight p k (stationaryState p k)) ∧
      incrementEnergy p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound = 0 ∧
      2 * velocityEnergy p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound =
        2 * work p k h (fun _ => balancedLoad p k) (stationaryState p k) m bound := by
  have jumps := (balanced_histories_keep_every_actual_state_form_and_residual p k h).2.2.1
  have increments : incrementEnergy p k h (fun _ => balancedLoad p k) (stationaryState p k)
      m bound = 0 := by
    change (∑ i : Fin m, ‖increment p k h (fun _ => balancedLoad p k)
      (stationaryState p k) (i.castLE bound)‖ ^ 2) = 0
    simp only [jumps, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
  refine ⟨by rw [stationary_nodes], increments, ?_⟩
  have identity := physical_energy_identity p k h (fun _ => balancedLoad p k)
    (stationaryState p k) m bound
  simpa only [stationary_nodes, increments, sub_self, zero_add] using identity

theorem empty_modal_grid_keeps_arbitrary_state_without_steps (p : Point) (k : Frequency)
    (initial : X p k) (a : ℝ) (h : Fin 0 → {r : ℝ // 0 < r})
    (f : Fin 0 → StrongDual ℝ (V p k)) :
    state p k h f initial 0 (by omega) = initial ∧
      (∀ t, affineState p k h f initial a t = initial) ∧
      (∫ t, ‖affineState p k h f initial a t - stateInclusion p k (rightForm p k h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t
    simp [affineState, FreeSurfaceHilbertTimeReconstruction.affineState]
  · rw [mismatch_quadrature]
    simp

section PublicValueGuards

variable (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
  (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k)

example (m : ℕ) (bound : m ≤ n) : state p k h f initial m bound =
    FreeSurfaceHilbertDiscreteHistory.state (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial m bound := rfl

example (i : Fin n) : formState p k h f initial i =
    FreeSurfaceHilbertDiscreteHistory.formState (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial i := rfl

example (i : Fin n) : increment p k h f initial i =
    FreeSurfaceHilbertDiscreteHistory.increment (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial i := rfl

example (i : Fin n) : dualDerivative p k h f initial i =
    FreeSurfaceHilbertDiscreteHistory.dualDerivative (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial i := rfl

example (m : ℕ) (bound : m ≤ n) : incrementEnergy p k h f initial m bound =
    FreeSurfaceHilbertDiscreteHistory.incrementEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial m bound := rfl

example (m : ℕ) (bound : m ≤ n) : velocityEnergy p k h f initial m bound =
    FreeSurfaceHilbertDiscreteHistory.velocityEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial m bound := rfl

example (m : ℕ) (bound : m ≤ n) : formEnergy p k h f initial m bound =
    FreeSurfaceHilbertDiscreteHistory.formEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial m bound := rfl

example (m : ℕ) (bound : m ≤ n) : dualEnergy p k h f initial m bound =
    FreeSurfaceHilbertDiscreteHistory.dualEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial m bound := rfl

example (m : ℕ) (bound : m ≤ n) : work p k h f initial m bound =
    FreeSurfaceHilbertDiscreteHistory.work (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial m bound := rfl

example (m : ℕ) (bound : m ≤ n) : loadEnergy p k h f m bound =
    FreeSurfaceHilbertDiscreteHistory.loadEnergy h f m bound := rfl

example (a t : ℝ) : affineState p k h f initial a t =
    FreeSurfaceHilbertTimeReconstruction.affineState (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial a t := rfl

example (a t : ℝ) : rightForm p k h f initial a t =
    FreeSurfaceHilbertTimeReconstruction.rightForm (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial a t := rfl

example (a t : ℝ) : stepDual p k h f initial a t =
    FreeSurfaceHilbertTimeReconstruction.stepDual (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial a t := rfl

example (a t : ℝ) : defect p k h f initial a t =
    FreeSurfaceHilbertTimeReconstruction.defect (stateInclusion p k) (formVelocity p k) (coupledForm p k)
      (coupledForm_self p k) (shifted p k) h f initial a t := rfl

example (a t : ℝ) : stepLoad p k h f a t = FreeSurfaceHilbertTimeReconstruction.stepLoad h f a t := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions

noncomputable section
section PublicStatementGuards

open Navier.Semantics Set MeasureTheory
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeFamilyRegressions
open FreeSurfaceModeStateSpaceRegressions FreeSurfaceModeWeakEnergyRegressions FreeSurfaceModeEvolutionHistory
open FreeSurfaceModeEvolutionHistoryRegressions
open FreeSurfaceHilbertDiscreteHistoryRegressions (unequalSteps)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertTimeReconstruction (finish mesh)
open scoped BigOperators ENNReal

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_w : Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k),
      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _w) (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k) _w))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k) _w))
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.shifted

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k →
                (_m : Nat) → LE.le.{0} _m _n → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.state

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → Fin _n → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → Fin _n → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k →
                Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.formEnergy

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualEnergy

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k → (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.work

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              (_m : Nat) → LE.le.{0} _m _n → Real :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k →
                Real → Real → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k →
                Real → Real → Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k →
                Real → Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k →
                Real → Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeStateSpace.W _p _k) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect

example :
    (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {_n : Nat} →
          (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
            (Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k)) →
              Real → Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial (OfNat.ofNat.{0} (nat_lit 0))
          (Nat.zero_le _n))
        _initial :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_zero

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HSub.hSub.{0, 0, 0}
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy _p _k _h _f _initial _m _bound))
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy _p _k _h _f _initial _m _bound)))
        (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.work _p _k _h _f _initial _m _bound)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_identity

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy _p _k _h _f _initial _m _bound))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_increment_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HPow.hPow.{0, 0, 0}
          (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound))
          (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_energy_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HPow.hPow.{0, 0, 0}
              (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound))
              (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy _p _k _h _f _initial _m _bound))
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy _p _k _h _f _initial _m _bound))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_dissipation_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HPow.hPow.{0, 0, 0}
              (Norm.norm.{0}
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h
                  (fun (_x : Fin _n) => OfNat.ofNat.{0} (nat_lit 0)) _initial _m _bound))
              (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy _p _k _h
              (fun (_x : Fin _n) => OfNat.ofNat.{0} (nat_lit 0)) _initial _m _bound))
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy _p _k _h
              (fun (_x : Fin _n) => OfNat.ofNat.{0} (nat_lit 0)) _initial _m _bound)))
        (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.homogeneous_energy

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial _other : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h (fun (_i : Fin _n) => HSub.hSub.{0, 0, 0} (_f _i) (_g _i))
          (HSub.hSub.{0, 0, 0} _initial _other) _m _bound)
        (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _g _other _m _bound)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_sub

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial _other : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_i : Fin _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h
          (fun (_i : Fin _n) => HSub.hSub.{0, 0, 0} (_f _i) (_g _i)) (HSub.hSub.{0, 0, 0} _initial _other) _i)
        (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h _f _initial _i)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h _g _other _i)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState_sub

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial _other : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_i : Fin _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h
          (fun (_i : Fin _n) => HSub.hSub.{0, 0, 0} (_f _i) (_g _i)) (HSub.hSub.{0, 0, 0} _initial _other) _i)
        (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h _f _initial _i)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h _g _other _i)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment_sub

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f _g : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial _other : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _g _other _m _bound)))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (Finset.sum.{0, 0} Finset.univ.{0} fun (_i : Fin _m) =>
            HPow.hPow.{0, 0, 0}
              (Norm.norm.{0}
                (HSub.hSub.{0, 0, 0}
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h _f _initial (Fin.castLE _bound _i))
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h _g _other (Fin.castLE _bound _i))))
              (OfNat.ofNat.{0} (nat_lit 2))))
        (HAdd.hAdd.{0, 0, 0}
          (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (HSub.hSub.{0, 0, 0} _initial _other)) (OfNat.ofNat.{0} (nat_lit 2)))
          (HDiv.hDiv.{0, 0, 0}
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h
              (fun (_i : Fin _n) => HSub.hSub.{0, 0, 0} (_f _i) (_g _i)) _m _bound)
            (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.comparison_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial _other : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0}
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _other _m _bound)))
        (Norm.norm.{0} (HSub.hSub.{0, 0, 0} _initial _other)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.same_load_contraction

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formEnergy _p _k _h _f _initial _m _bound)
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound))
          (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _m _bound)
            (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
              (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound)
                (OfNat.ofNat.{0} (nat_lit 2)))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.full_form_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_i : Fin _n),
      Eq.{1} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h _f _initial _i)
        (Navier.Semantics.FreeSurfaceModeResolvent.resolvent _p _k (Subtype.val.{1} (_h _i)) (Subtype.property.{1} (_h _i))
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _i.val (LT.lt.le.{0} _i.isLt)) (_f _i)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState_resolvent

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_i : Fin _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial
          (HAdd.hAdd.{0, 0, 0} _i.val (OfNat.ofNat.{0} (nat_lit 1))) (Nat.succ_le_of_lt _i.isLt))
        (Navier.Semantics.FreeSurfaceModeResolvent.stateStep _p _k (Subtype.val.{1} (_h _i)) (Subtype.property.{1} (_h _i))
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _i.val (LT.lt.le.{0} _i.isLt)) (_f _i)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_succ

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k)
      (_candidate : (_m : Nat) → LE.le.{0} _m _n → Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k),
      Eq.{1} (_candidate (OfNat.ofNat.{0} (nat_lit 0)) (Nat.zero_le _n)) _initial →
        (∀ (_i : Fin _n),
            Eq.{1} (_candidate (HAdd.hAdd.{0, 0, 0} _i.val (OfNat.ofNat.{0} (nat_lit 1))) (Nat.succ_le_of_lt _i.isLt))
              (Navier.Semantics.FreeSurfaceModeResolvent.stateStep _p _k (Subtype.val.{1} (_h _i)) (Subtype.property.{1} (_h _i))
                (_candidate _i.val (LT.lt.le.{0} _i.isLt)) (_f _i))) →
          ∀ (_m : Nat) (_bound : LE.le.{0} _m _n),
            Eq.{1} (_candidate _m _bound) (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_recursion_unique

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1}
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0}
            (HSub.hSub.{0, 0, 0}
              (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound))
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _m _bound)))
              (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k) _initial)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k) _initial)))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy _p _k _h _f _initial _m _bound))
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy _p _k _h _f _initial _m _bound)))
        (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.work _p _k _h _f _initial _m _bound)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.physical_energy_identity

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      Eq.{1} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy _p _k _h _f _initial _m _bound)
        (Finset.sum.{0, 0} Finset.univ.{0} fun (_i : Fin _m) =>
          HMul.hMul.{0, 0, 0} (Subtype.val.{1} (_h (Fin.castLE _bound _i)))
            (HPow.hPow.{0, 0, 0}
              (Norm.norm.{0}
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h _f _initial (Fin.castLE _bound _i))))
              (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy_eq

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_i : Fin _n),
      Eq.{1} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative _p _k _h _f _initial _i)
        (HSub.hSub.{0, 0, 0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert _p _k) (_f _i))
          (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h _f _initial _i))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative_balance

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a _t : Real),
      Eq.{1} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual _p _k _h _f _initial _a _t)
        (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad _p _k _h _f _a)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a) _t) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.step_balance

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      LE.le.{0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity _p _k)) (OfNat.ofNat.{0} (nat_lit 1)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.formVelocity_opNorm_le

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualEnergy _p _k _h _f _initial _m _bound)
        (HAdd.hAdd.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k))
                (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formEnergy _p _k _h _f _initial _m _bound))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.dual_derivative_form_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_m : Nat) (_bound : LE.le.{0} _m _n),
      LE.le.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualEnergy _p _k _h _f _initial _m _bound)
        (HAdd.hAdd.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k))
                (OfNat.ofNat.{0} (nat_lit 2))))
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound))
              (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _m _bound)
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                  (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _m _bound)
                    (OfNat.ofNat.{0} (nat_lit 2)))))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.dual_derivative_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState _p _k _h _f _initial _a _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a _t))))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 1)) : Real) (OfNat.ofNat.{0} (nat_lit 3)))
          (Finset.sum.{0, 0} Finset.univ.{0} fun (_i : Fin _n) =>
            HMul.hMul.{0, 0, 0} (Subtype.val.{1} (_h _i))
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h _f _initial _i))
                (OfNat.ofNat.{0} (nat_lit 2))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.mismatch_quadrature

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState _p _k _h _f _initial _a _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a _t))))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0}
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h) (OfNat.ofNat.{0} (nat_lit 3)))
          (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
            (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _n le_rfl.{0})
              (OfNat.ofNat.{0} (nat_lit 2))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.mismatch_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a _t : Real),
      LE.le.{0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect _p _k _h _f _initial _a _t))
        (HMul.hMul.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
          (Norm.norm.{0}
            (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState _p _k _h _f _initial _a _t)
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a _t))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect_norm_le

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect _p _k _h _f _initial _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0}
          (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
            (OfNat.ofNat.{0} (nat_lit 2)))
          (HMul.hMul.{0, 0, 0}
            (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h)
              (OfNat.ofNat.{0} (nat_lit 3)))
            (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
              (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _n le_rfl.{0})
                (OfNat.ofNat.{0} (nat_lit 2)))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect_integral_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        LE.le.{0}
          (Norm.norm.{0}
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect _p _k _h _f _initial _a _t)))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k))
              (MeasureTheory.integral.{0, 0}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                    (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
                  fun (_t : Real) =>
                  HPow.hPow.{0, 0, 0} (Norm.norm.{0} (deriv.{0, 0} _θ _t)) (OfNat.ofNat.{0} (nat_lit 2))).sqrt)
            (HMul.hMul.{0, 0, 0}
                (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h)
                  (OfNat.ofNat.{0} (nat_lit 3)))
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                  (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _n le_rfl.{0})
                    (OfNat.ofNat.{0} (nat_lit 2))))).sqrt) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.test_defect_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        Eq.{1}
          (HAdd.hAdd.{0, 0, 0}
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.pivot _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState _p _k _h _f _initial _a _t)))
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (_θ _t) (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual _p _k _h _f _initial _a _t)))
          (HSub.hSub.{0, 0, 0}
            (HSMul.hSMul.{0, 0, 0} (_θ (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.pivot _p _k)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _n le_rfl.{0})))
            (HSMul.hSMul.{0, 0, 0} (_θ _a)
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.pivot _p _k) _initial))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.affine_boundary_formula

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        Eq.{1}
          (HAdd.hAdd.{0, 0, 0}
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a _t)))
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (_θ _t) (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual _p _k _h _f _initial _a _t)))
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0}
              (HSMul.hSMul.{0, 0, 0} (_θ (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.pivot _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h _f _initial _n le_rfl.{0})))
              (HSMul.hSMul.{0, 0, 0} (_θ _a)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.pivot _p _k) _initial)))
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect _p _k _h _f _initial _a _t))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.boundary_formula

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual _p _k _h _f _initial _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _n le_rfl.{0}))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k))
                (OfNat.ofNat.{0} (nat_lit 2))))
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _n le_rfl.{0}))
              (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _n le_rfl.{0})
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                  (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy _p _k _h _f _n le_rfl.{0})
                    (OfNat.ofNat.{0} (nat_lit 2)))))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual_integral_bound

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r),
      And
        (∀ (_m : Nat) (_bound : LE.le.{0} _m _n),
          Eq.{1}
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h
              (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _m _bound)
            (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k))
        (And
          (∀ (_i : Fin _n),
            Eq.{1}
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState _p _k _h
                (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _i)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryForm _p _k))
          (And
            (∀ (_i : Fin _n),
              Eq.{1}
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment _p _k _h
                  (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                  (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _i)
                (OfNat.ofNat.{0} (nat_lit 0)))
            (∀ (_i : Fin _n),
              Eq.{1}
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative _p _k _h
                  (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                  (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _i)
                (OfNat.ofNat.{0} (nat_lit 0))))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_histories_keep_every_actual_state_form_and_residual

example :
    ∀ (p : Point) (k : Frequency)
        (f g : StrongDual ℝ (V p k)) (initial : X p k),
    state p k unequalSteps ![f, g] initial 2 (by omega) =
          FreeSurfaceModeResolvent.stateStep p k 3 (by norm_num)
            (FreeSurfaceModeResolvent.stateStep p k 1 (by norm_num) initial f) g :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.two_unequal_modal_steps_are_successive_committed_calls

example :
    ∀ (p : Point) (k : Frequency),
    work p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) 2 (by omega) =
            4 * ‖transverseVelocity p k‖ ^ 2 ∧
          velocityEnergy p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) 2 (by omega) =
            4 * ‖transverseVelocity p k‖ ^ 2 ∧
          0 < work p k unequalSteps (fun _ => balancedLoad p k) (stationaryState p k) 2 (by omega) ∧
          balancedLoad p k ≠ 0 :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.unequal_balanced_history_has_positive_work_and_dissipation

example :
    restoringWeight nominalPoint diagonal = 3 ∧ restoringWeight nominalPoint doubleX = 5 ∧
          (physicalHeight nominalPoint diagonal (state nominalPoint diagonal unequalSteps
            (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega))) 0 = 1 ∧
          (physicalHeight nominalPoint diagonal (state nominalPoint diagonal unequalSteps
            (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega))) 1 = -1 ∧
          stateNormSq nominalPoint diagonal
            (velocity nominalPoint diagonal (state nominalPoint diagonal unequalSteps
              (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega)))
            (physicalHeight nominalPoint diagonal (state nominalPoint diagonal unequalSteps
              (fun _ => balancedLoad nominalPoint diagonal) (stationaryState nominalPoint diagonal) 2 (by omega))) =
              ‖inclusion nominalPoint diagonal (transverseVelocity nominalPoint diagonal)‖ ^ 2 + 6 ∧
          stateNormSq nominalPoint doubleX
            (velocity nominalPoint doubleX (state nominalPoint doubleX unequalSteps
              (fun _ => balancedLoad nominalPoint doubleX) (stationaryState nominalPoint doubleX) 2 (by omega)))
            (physicalHeight nominalPoint doubleX (state nominalPoint doubleX unequalSteps
              (fun _ => balancedLoad nominalPoint doubleX) (stationaryState nominalPoint doubleX) 2 (by omega))) =
              ‖inclusion nominalPoint doubleX (transverseVelocity nominalPoint doubleX)‖ ^ 2 + 10 :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.diagonal_and_double_histories_retain_signed_phases_and_restoring_weights

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceModeFamily.V _p _k))
      (_initial : Navier.Semantics.FreeSurfaceModeStateSpace.X _p _k) (_a _t : Real),
      And
        (Eq.{1} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual _p _k _h _f _initial _a _t)
          (HSub.hSub.{0, 0, 0}
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert _p _k)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad _p _k _h _f _a _t))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm _p _k)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a _t))))
        (Eq.{1} (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual _p _k _h _f _initial _a _t)
          (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs _p _k
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad _p _k _h _f _a)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h _f _initial _a) _t)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.modal_step_function_is_the_actual_weak_energy_rhs

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (HSub.hSub.{0, 0, 0}
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState _p _k _h
                  (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                  (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _a _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion _p _k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm _p _k _h
                    (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                    (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _a _t))))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (OfNat.ofNat.{0} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_modal_reconstruction_has_zero_integrated_mismatch

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceModeFamily.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_m : Nat)
      (_bound : LE.le.{0} _m _n),
      And
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h
                (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _m _bound))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state _p _k _h
                (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _m _bound)))
          (Navier.Semantics.FreeSurfaceModeFamily.stateNormSq _p _k
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.velocity _p _k)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight _p _k)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k))))
        (And
          (Eq.{1}
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy _p _k _h
              (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
              (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _m _bound)
            (OfNat.ofNat.{0} (nat_lit 0)))
          (Eq.{1}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy _p _k _h
                (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _m _bound))
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.work _p _k _h
                (fun (_x : Fin _n) => Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.balancedLoad _p _k)
                (Navier.Semantics.FreeSurfaceModeWeakEnergyRegressions.stationaryState _p _k) _m _bound)))) :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_finite_history_satisfies_the_actual_physical_energy_identity

example :
    ∀ (p : Point) (k : Frequency)
        (initial : X p k) (a : ℝ) (h : Fin 0 → {r : ℝ // 0 < r})
        (f : Fin 0 → StrongDual ℝ (V p k)),
    state p k h f initial 0 (by omega) = initial ∧
          (∀ t, affineState p k h f initial a t = initial) ∧
          (∫ t, ‖affineState p k h f initial a t - stateInclusion p k (rightForm p k h f initial a t)‖ ^ 2
            ∂timeMeasure a (finish h a)) = 0 :=
  @Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.empty_modal_grid_keeps_arbitrary_state_without_steps

end PublicStatementGuards

section ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.shifted

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.state

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.formEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.formEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.work

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.affineState

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_increment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_increment_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_dissipation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.energy_dissipation_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.homogeneous_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.homogeneous_energy

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_sub

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState_sub

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.increment_sub

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.comparison_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.same_load_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.same_load_contraction

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.full_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.full_form_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState_resolvent

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_succ

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_recursion_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.state_recursion_unique

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.physical_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.physical_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy_eq

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative_balance

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.step_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.step_balance

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.formVelocity_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.formVelocity_opNorm_le

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.dual_derivative_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.dual_derivative_form_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.dual_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.dual_derivative_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.mismatch_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.mismatch_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.mismatch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.mismatch_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.test_defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.test_defect_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.affine_boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.affine_boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_histories_keep_every_actual_state_form_and_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_histories_keep_every_actual_state_form_and_residual

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.two_unequal_modal_steps_are_successive_committed_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.two_unequal_modal_steps_are_successive_committed_calls

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.unequal_balanced_history_has_positive_work_and_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.unequal_balanced_history_has_positive_work_and_dissipation

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.diagonal_and_double_histories_retain_signed_phases_and_restoring_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.diagonal_and_double_histories_retain_signed_phases_and_restoring_weights

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.modal_step_function_is_the_actual_weak_energy_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.modal_step_function_is_the_actual_weak_energy_rhs

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_modal_reconstruction_has_zero_integrated_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_modal_reconstruction_has_zero_integrated_mismatch

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_finite_history_satisfies_the_actual_physical_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.balanced_finite_history_satisfies_the_actual_physical_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.empty_modal_grid_keeps_arbitrary_state_without_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions.empty_modal_grid_keeps_arbitrary_state_without_steps

end ExactPublicAxiomGuards
end
