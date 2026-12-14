import Navier.Semantics.FreeSurfaceHilbertTimeReconstruction
import Navier.Semantics.FreeSurfaceModeResolvent
import Navier.Semantics.FreeSurfaceModeWeakEnergy

/-! Actual finite modal histories and their retained time reconstruction defect. -/

namespace Navier.Semantics.FreeSurfaceModeEvolutionHistory

open Set MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertDiscreteHistory (elapsed)
open FreeSurfaceHilbertTimeReconstruction (grid finish cellStart cellEnd cell mesh)
open scoped BigOperators Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem shifted (p : Point) (k : Frequency) (w : W p k) :
    ‖w‖ ^ 2 ≤ ‖formVelocity p k w‖ ^ 2 + ‖stateInclusion p k w‖ ^ 2 := by
  simpa only [shiftedForm_self] using shiftedForm_coercive p k w

abbrev state (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) : (m : ℕ) → m ≤ n → X p k :=
  FreeSurfaceHilbertDiscreteHistory.state (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial

abbrev formState (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) : Fin n → W p k :=
  FreeSurfaceHilbertDiscreteHistory.formState (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial

abbrev increment (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) : Fin n → X p k :=
  FreeSurfaceHilbertDiscreteHistory.increment (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial

abbrev dualDerivative (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) : Fin n → StrongDual ℝ (W p k) :=
  FreeSurfaceHilbertDiscreteHistory.dualDerivative (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial

abbrev incrementEnergy (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.incrementEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

abbrev velocityEnergy (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.velocityEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

abbrev formEnergy (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.formEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

abbrev dualEnergy (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.dualEnergy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

abbrev work (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.work (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

abbrev loadEnergy (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k))
    (m : ℕ) (bound : m ≤ n) : ℝ :=
  FreeSurfaceHilbertDiscreteHistory.loadEnergy h f m bound

abbrev affineState (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (a t : ℝ) : X p k :=
  FreeSurfaceHilbertTimeReconstruction.affineState (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a t

abbrev rightForm (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (a t : ℝ) : W p k :=
  FreeSurfaceHilbertTimeReconstruction.rightForm (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a t

abbrev stepDual (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (a t : ℝ) : StrongDual ℝ (W p k) :=
  FreeSurfaceHilbertTimeReconstruction.stepDual (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a t

abbrev defect (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (a t : ℝ) : StrongDual ℝ (W p k) :=
  FreeSurfaceHilbertTimeReconstruction.defect (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a t

abbrev stepLoad (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k)) (a t : ℝ) :
    StrongDual ℝ (V p k) := FreeSurfaceHilbertTimeReconstruction.stepLoad h f a t

theorem state_zero (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) :
    state p k h f initial 0 (Nat.zero_le n) = initial := rfl

theorem energy_identity (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h f initial m bound‖ ^ 2 - ‖initial‖ ^ 2 + incrementEnergy p k h f initial m bound +
      2 * velocityEnergy p k h f initial m bound = 2 * work p k h f initial m bound :=
  FreeSurfaceHilbertDiscreteHistory.energy_identity (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

theorem energy_increment_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h f initial m bound‖ ^ 2 + incrementEnergy p k h f initial m bound ≤
      ‖initial‖ ^ 2 + loadEnergy p k h f m bound / 2 :=
  FreeSurfaceHilbertDiscreteHistory.energy_increment_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

theorem state_energy_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h f initial m bound‖ ^ 2 ≤ ‖initial‖ ^ 2 + loadEnergy p k h f m bound / 2 :=
  FreeSurfaceHilbertDiscreteHistory.state_energy_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

theorem energy_dissipation_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h f initial m bound‖ ^ 2 + incrementEnergy p k h f initial m bound +
      velocityEnergy p k h f initial m bound ≤ ‖initial‖ ^ 2 + loadEnergy p k h f m bound :=
  FreeSurfaceHilbertDiscreteHistory.energy_dissipation_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

theorem homogeneous_energy (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (initial : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h (fun _ => 0) initial m bound‖ ^ 2 +
      incrementEnergy p k h (fun _ => 0) initial m bound +
      2 * velocityEnergy p k h (fun _ => 0) initial m bound = ‖initial‖ ^ 2 :=
  FreeSurfaceHilbertDiscreteHistory.homogeneous_energy (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h initial m bound

theorem state_sub (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p k)) (initial other : (X p k)) (m : ℕ) (bound : m ≤ n) :
    state p k h (fun i => f i - g i) (initial - other) m bound =
      state p k h f initial m bound - state p k h g other m bound :=
  FreeSurfaceHilbertDiscreteHistory.state_sub (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f g initial other m bound

theorem formState_sub (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p k)) (initial other : (X p k)) (i : Fin n) :
    formState p k h (fun i => f i - g i) (initial - other) i =
      formState p k h f initial i - formState p k h g other i :=
  FreeSurfaceHilbertDiscreteHistory.formState_sub (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f g initial other i

theorem increment_sub (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p k)) (initial other : (X p k)) (i : Fin n) :
    increment p k h (fun i => f i - g i) (initial - other) i =
      increment p k h f initial i - increment p k h g other i :=
  FreeSurfaceHilbertDiscreteHistory.increment_sub (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f g initial other i

theorem comparison_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f g : Fin n → StrongDual ℝ (V p k)) (initial other : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h f initial m bound - state p k h g other m bound‖ ^ 2 +
      (∑ i : Fin m, ‖increment p k h f initial (i.castLE bound) -
        increment p k h g other (i.castLE bound)‖ ^ 2) ≤
      ‖initial - other‖ ^ 2 + loadEnergy p k h (fun i => f i - g i) m bound / 2 :=
  FreeSurfaceHilbertDiscreteHistory.comparison_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f g initial other m bound

theorem same_load_contraction (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial other : (X p k)) (m : ℕ) (bound : m ≤ n) :
    ‖state p k h f initial m bound - state p k h f other m bound‖ ≤ ‖initial - other‖ :=
  FreeSurfaceHilbertDiscreteHistory.same_load_contraction (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial other m bound

theorem full_form_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (m : ℕ) (bound : m ≤ n) :
    formEnergy p k h f initial m bound ≤ ‖initial‖ ^ 2 + loadEnergy p k h f m bound +
      elapsed h m bound * (‖initial‖ ^ 2 + loadEnergy p k h f m bound / 2) :=
  FreeSurfaceHilbertDiscreteHistory.full_form_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound

theorem formState_resolvent (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (i : Fin n) :
    formState p k h f initial i = FreeSurfaceModeResolvent.resolvent p k (h i).1 (h i).2
      (state p k h f initial i i.isLt.le) (f i) := by
  apply FreeSurfaceModeResolvent.resolvent_unique p k (h i).1 (h i).2
  have equation := FreeSurfaceHilbertDiscreteHistory.formState_spec (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial i
  ext test
  have tested := congrArg (fun ell : StrongDual ℝ (W p k) => ell test) equation
  simpa only [FreeSurfaceHilbertTimeRegularization.formPivot,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
    FreeSurfaceHilbertTimeRegularization.pivot_apply, pivot_apply,
    FreeSurfaceImplicitHilbertStep.momentum_apply, momentumInsert_apply] using tested

theorem state_succ (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (i : Fin n) :
    state p k h f initial (i + 1) (Nat.succ_le_of_lt i.isLt) =
      FreeSurfaceModeResolvent.stateStep p k (h i).1 (h i).2
        (state p k h f initial i i.isLt.le) (f i) := by
  rw [FreeSurfaceModeResolvent.stateStep, ← formState_resolvent p k h f initial i]
  exact FreeSurfaceHilbertDiscreteHistory.state_succ (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial i

/-- The actual modal step recurrence fixes every prefix, including an arbitrary initial state. -/
theorem state_recursion_unique (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k)
    (candidate : (m : ℕ) → m ≤ n → X p k)
    (atZero : candidate 0 (Nat.zero_le n) = initial)
    (updates : ∀ i : Fin n, candidate (i + 1) (Nat.succ_le_of_lt i.isLt) =
      FreeSurfaceModeResolvent.stateStep p k (h i).1 (h i).2
        (candidate i i.isLt.le) (f i)) :
    ∀ m bound, candidate m bound = state p k h f initial m bound := by
  intro m
  induction m with
  | zero => exact fun _ => atZero
  | succ m ih =>
    intro bound
    let i : Fin n := ⟨m, Nat.lt_of_succ_le bound⟩
    change candidate (i + 1) _ = state p k h f initial (i + 1) _
    rw [updates i, state_succ, ih i.isLt.le]

theorem physical_energy_identity (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) :
    stateNormSq p k (velocity p k (state p k h f initial m bound))
        (physicalHeight p k (state p k h f initial m bound)) -
      stateNormSq p k (velocity p k initial) (physicalHeight p k initial) +
      incrementEnergy p k h f initial m bound + 2 * velocityEnergy p k h f initial m bound =
        2 * work p k h f initial m bound := by
  simpa only [stateNormSq, ← physical_state_norm_sq] using energy_identity p k h f initial m bound

theorem velocityEnergy_eq (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) :
    velocityEnergy p k h f initial m bound =
      ∑ i : Fin m, (h (i.castLE bound)).1 * ‖formVelocity p k (formState p k h f initial (i.castLE bound))‖ ^ 2 := rfl

theorem dualDerivative_balance (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (i : Fin n) :
    dualDerivative p k h f initial i =
      momentumInsert p k (f i) - coupledForm p k (formState p k h f initial i) :=
  FreeSurfaceHilbertDiscreteHistory.dualDerivative_balance (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial i

theorem step_balance (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (a t : ℝ) :
    stepDual p k h f initial a t =
      FreeSurfaceModeWeakEnergy.evolutionRhs p k (stepLoad p k h f a) (rightForm p k h f initial a) t :=
  FreeSurfaceHilbertTimeReconstruction.step_balance (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a t

theorem formVelocity_opNorm_le (p : Point) (k : Frequency) : ‖formVelocity p k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  simpa only [one_mul] using formVelocity_norm p k w

theorem dual_derivative_form_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) :
    dualEnergy p k h f initial m bound ≤ 2 * loadEnergy p k h f m bound +
      2 * ‖coupledForm p k‖ ^ 2 * formEnergy p k h f initial m bound := by
  have estimate := FreeSurfaceHilbertDiscreteHistory.dual_derivative_form_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial m bound
  have loadNonneg : 0 ≤ loadEnergy p k h f m bound := by
    change 0 ≤ ∑ i : Fin m, (h (i.castLE bound)).1 * ‖f (i.castLE bound)‖ ^ 2
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h _).2.le (sq_nonneg _)
  have coefficient : 2 * ‖formVelocity p k‖ ^ 2 ≤ 2 := by
    nlinarith [formVelocity_opNorm_le p k, norm_nonneg (formVelocity p k)]
  exact estimate.trans (add_le_add (mul_le_mul_of_nonneg_right coefficient loadNonneg) le_rfl)

theorem dual_derivative_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (m : ℕ) (bound : m ≤ n) :
    dualEnergy p k h f initial m bound ≤ 2 * loadEnergy p k h f m bound +
      2 * ‖coupledForm p k‖ ^ 2 * (‖initial‖ ^ 2 + loadEnergy p k h f m bound +
        FreeSurfaceHilbertDiscreteHistory.elapsed h m bound * (‖initial‖ ^ 2 + loadEnergy p k h f m bound / 2)) := by
  have estimate := dual_derivative_form_bound p k h f initial m bound
  have scaled := mul_le_mul_of_nonneg_left (full_form_bound p k h f initial m bound)
    (show 0 ≤ 2 * ‖coupledForm p k‖ ^ 2 by positivity)
  linarith

theorem mismatch_quadrature (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a : ℝ) :
    (∫ t, ‖affineState p k h f initial a t - (stateInclusion p k) (rightForm p k h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) =
      (1 / 3 : ℝ) * ∑ i, (h i).1 * ‖increment p k h f initial i‖ ^ 2 := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.mismatch_quadrature (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a

theorem mismatch_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a : ℝ) :
    (∫ t, ‖affineState p k h f initial a t - (stateInclusion p k) (rightForm p k h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) ≤
      mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p k h f n le_rfl / 2) := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.mismatch_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a

theorem defect_norm_le (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a t : ℝ) :
    ‖defect p k h f initial a t‖ ≤
      ‖(stateInclusion p k)‖ * ‖affineState p k h f initial a t - (stateInclusion p k) (rightForm p k h f initial a t)‖ := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.defect_norm_le (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a t

theorem defect_integral_bound (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a : ℝ) :
    (∫ t, ‖defect p k h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      ‖(stateInclusion p k)‖ ^ 2 * (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p k h f n le_rfl / 2)) := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.defect_integral_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a

theorem test_defect_bound (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    ‖∫ t, deriv θ t • defect p k h f initial a t ∂timeMeasure a (finish h a)‖ ≤
      ‖(stateInclusion p k)‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a (finish h a)) *
        Real.sqrt (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p k h f n le_rfl / 2)) := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.test_defect_bound (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a θ smooth

theorem affine_boundary_formula (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • FreeSurfaceModeStateSpace.pivot p k (affineState p k h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual p k h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • FreeSurfaceModeStateSpace.pivot p k (state p k h f initial n le_rfl) - θ a • FreeSurfaceModeStateSpace.pivot p k initial := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.affine_boundary_formula (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a θ smooth

theorem boundary_formula (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : (X p k)) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • FreeSurfaceModeWeakEnergy.formPivot p k (rightForm p k h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual p k h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • FreeSurfaceModeStateSpace.pivot p k (state p k h f initial n le_rfl) - θ a • FreeSurfaceModeStateSpace.pivot p k initial -
        (∫ t, deriv θ t • defect p k h f initial a t ∂timeMeasure a (finish h a)) := by
  simpa only [FreeSurfaceModeWeakEnergy.generic_pivot, FreeSurfaceModeWeakEnergy.generic_formPivot] using
    FreeSurfaceHilbertTimeReconstruction.boundary_formula (stateInclusion p k) (formVelocity p k) (coupledForm p k)
    (coupledForm_self p k) (shifted p k) h f initial a θ smooth

theorem stepDual_integral_bound (p : Point) (k : Frequency) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k) (a : ℝ) :
    (∫ t, ‖stepDual p k h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      2 * loadEnergy p k h f n le_rfl + 2 * ‖coupledForm p k‖ ^ 2 *
        (‖initial‖ ^ 2 + loadEnergy p k h f n le_rfl +
          FreeSurfaceHilbertDiscreteHistory.elapsed h n le_rfl * (‖initial‖ ^ 2 + loadEnergy p k h f n le_rfl / 2)) := by
  rw [FreeSurfaceHilbertTimeReconstruction.stepDual_quadrature]
  exact dual_derivative_bound p k h f initial n le_rfl

end
end Navier.Semantics.FreeSurfaceModeEvolutionHistory
