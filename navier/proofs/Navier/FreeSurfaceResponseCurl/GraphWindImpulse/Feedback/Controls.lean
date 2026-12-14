import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.ControlsLid
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Bounds
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ControlsReceipt
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Moments

/-! Full-cell cubic wind impulses on two exact solutions with the same wind
and initially flat height. The incoming velocity increment is prescribed for
this control; the runnable feedback witness computes its first and second
kicks from their own graph-minus-lid covectors. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseResidualSource
open GraphWindImpulse.Controls (lidBlindHeight lidBlindWind lidBlindIndex lidBlindGraphLoad
  lidBlindLidLoad lid_invisible_transverse_test unitParameters xCosine)
open Continuation
open Projection (BasisIndex)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev p : Parameters := unitParameters.parameters

def path (a : ℚ) : Path :=
  ⟨trajectory, ⟨oldState a, ⟨0, 0⟩⟩, fun _ => ⟨endState a, ⟨0, 0⟩⟩⟩

theorem path_wind (a : ℚ) : (path a).wind = crossedCell := wind_eq

@[simp] private theorem endState_zero : endState 0 = ⟨0, 0⟩ := by
  apply StageState.ext
  · funext s m ph i
    simp [endState]
  · funext m ph
    simp [endState]

theorem reference_stored : path 0 = Path.stored trajectory := by
  have old : oldState 0 = flatOld := by
    apply StageState.ext
    · funext s m ph i
      simp [oldState, Wake.addState, initialIncrement]
    · simp [oldState, Wake.addState, initialIncrement]
  have storedOld : wordState trajectory.receipt.source = flatOld := source_state
  have storedStage (j : Fin 2) : wordState (Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry
      trajectory.receipt.stages j) = endState 0 := stored_stage j
  simp [path, Path.stored, old, storedOld, storedStage]

private theorem zero_fits : crossedCell.zeroLoad.Fits ⟨0, 0⟩ (fun _ => ⟨0, 0⟩) := by
  intro m j r ph _ _
  have zero (row : Fin 17) : (⟨0, 0⟩ : StageState).coordinate m row ph = 0 := by
    rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp
  rw [WindCell.zeroLoad_load]
  simp only [WindCell.rowResidual, stageRate_coordinate, zero]
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    simp [crossedCell, WindCell.zeroLoad, stageRateQ, forceQ, TractionQ.zero,
      poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ, transverseQ]

theorem path_forced (a : ℚ) : (path a).Forced := by
  rw [Path.Forced, path_wind]
  exact ⟨crossed_fits a, zero_fits⟩

/-- Both solutions use the original Cartesian source row on the very same receipt. -/
theorem path_original_rows (a : ℚ) (m : Fin 3) (j : Fin 2) (r : Fin 17) (ph : Fin 2)
    (hj : j.val < Capture.stageCount receipt.method) (hr : crossedCell.ActiveRow r) :
    originalStageRow receipt receipt_domain (path a).old.coefficients
      (fun k => ((path a).stages k).coefficients) m j r ph = 0 := by
  exact (path a).original_rows (path_forced a) receipt_domain m j r ph hj (by rwa [path_wind])

theorem path_initial_increment (a : ℚ) :
    (path a).old = (path 0).old.add ⟨initialIncrement a, ⟨0, 0⟩⟩ ∧
      (initialIncrement a).height = 0 := by
  have old : (path 0).old.rational = flatOld := by
    rw [reference_stored]
    exact source_state
  constructor
  · unfold Wake.SplitState.add
    rw [old]
    have zero : Wake.addState ⟨0, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ := by simp [Wake.addState]
    change (⟨oldState a, ⟨0, 0⟩⟩ : Wake.SplitState) =
      ⟨Wake.addState flatOld (initialIncrement a), Wake.addState ⟨0, 0⟩ ⟨0, 0⟩⟩
    rw [zero]
    rfl
  · rfl

private theorem physical_parameters : trajectory.parameters = p :=
  congrArg ResidualPolynomial.RationalParameters.parameters parameters_eq

private theorem depth_one : p.physical.1.depth = 1 := by
  norm_num [p, unitParameters, ResidualPolynomial.RationalParameters.parameters]

private theorem fundamental_one : p.fundamental = 1 := by
  norm_num [p, unitParameters, ResidualPolynomial.RationalParameters.parameters]

private theorem euler_power (b c : ℚ) (j : Fin 3) :
    denseCoefficient .BackwardEuler 0 b c j = (![0, b, 0] : Fin 3 → ℚ) j := by
  unfold denseCoefficient
  simpa only [ResidualMoments.eulerCoefficients, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    using TemporalTable.euler_action (![0, b, c] : Fin 3 → ℚ) j

private theorem rational_height (a : ℚ) (j m : Fin 3) (ph : Fin 2) :
    (path a).rationalHeight j m ph = (![0, (endState a).height m ph, 0] : Fin 3 → ℚ) j := by
  change denseCoefficient .BackwardEuler ((oldState a).height m ph)
    ((endState a).height m ph) ((endState a).height m ph) j = _
  have zero : (oldState a).height m ph = 0 := by simp [oldState, Wake.addState, flatOld, initialIncrement]
  rw [zero, euler_power]

private theorem radical_height (a : ℚ) (j m : Fin 3) (ph : Fin 2) :
    (path a).inverseRootTwoHeight j m ph = 0 := by
  change denseCoefficient .BackwardEuler 0 0 0 j = 0
  rw [euler_power]
  fin_cases j <;> rfl

theorem path_graph (a : ℚ) (θ : ℝ) : (path a).graph θ = lidBlindHeight p ((a : ℝ) * θ) := by
  rw [Path.graph_eq_phaseField]
  unfold phaseField lidBlindHeight
  change physicalHeight trajectory.parameters _ = _
  rw [physical_parameters]
  apply congrArg (physicalHeight p)
  funext m
  apply PiLp.ext
  intro ph
  change Trajectory.powerValue θ (fun j => (path a).rationalHeight j m ph) +
    inverseRootTwo * Trajectory.powerValue θ (fun j => (path a).inverseRootTwoHeight j m ph) =
    (![if m = 1 then (a : ℝ) * θ else 0, 0] : Fin 2 → ℝ) ph
  fin_cases ph <;> by_cases hm : m = 1 <;>
    simp [Trajectory.powerValue, rational_height, radical_height, Fin.sum_univ_three,
      Matrix.cons_val_two, endState, hm]

private theorem zero_height : lidBlindHeight p 0 = 0 := by
  funext x
  simp [lidBlindHeight, physicalHeight, bandHeight, height_apply]

theorem reference_graph (θ : ℝ) : (path 0).graph θ = 0 := by simp [path_graph, zero_height]

theorem path_initial_graph (a : ℚ) : (path a).graph 0 = 0 := by simp [path_graph, zero_height]

private theorem trajectory_load_power (m i : Fin 3) (ph : Fin 2) (j : Fin 2) :
    trajectory.loadCoefficient m i ph j = if j = 0 ∧ m = 0 ∧ i = 1 ∧ ph = 0 then 1 else 0 := by
  have xCase (n : Fin 2 → ℚ) (u : Fin 2 → Fin 2 → ℚ) :
      Fin.lastCases n u (0 : Fin 3) = u 0 := rfl
  have yCase (n : Fin 2 → ℚ) (u : Fin 2 → Fin 2 → ℚ) :
      Fin.lastCases n u (1 : Fin 3) = u 1 := rfl
  have zCase (n : Fin 2 → ℚ) (u : Fin 2 → Fin 2 → ℚ) :
      Fin.lastCases n u (2 : Fin 3) = n := rfl
  rw [Trajectory.loadCoefficient, (trajectory_load m).1, (trajectory_load m).2]
  fin_cases i <;> fin_cases j <;>
    simp [Trajectory.cartesianPhase, wind, xCase, yCase, zCase]

theorem trajectory_applied (θ : ℝ) : trajectory.applied θ = lidBlindWind p 1 := by
  funext x i
  rw [Trajectory.applied, physical_parameters, lidBlindWind]
  by_cases hi : i = 1
  · subst i
    rw [if_pos rfl, xCosine]
    apply congrArg (fun f => physicalHeight p f x)
    funext m
    apply PiLp.ext
    intro ph
    change Trajectory.powerValue θ (trajectory.loadCoefficient m 1 ph) =
      (![if m = 0 then (1 : ℝ) else 0, 0] : Fin 2 → ℝ) ph
    fin_cases ph <;> simp [Trajectory.powerValue, trajectory_load_power, Fin.sum_univ_two, apply_ite]
  · simp [Trajectory.powerValue, trajectory_load_power, hi,
      physicalHeight, bandHeight, height_apply]

theorem path_clearance (a : ℚ) (small : |a| ≤ 1 / 8) : (path a).ClearanceChecked := by
  have rational : (path a).rationalCap = |a| := by
    norm_num [Path.rationalCap, limbCap, phaseCap, rational_height, endState, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.cons_val_two, show (2 : Fin 3) ≠ 1 by decide]
  have radical : (path a).inverseRootTwoCap = 0 := by
    simp [Path.inverseRootTwoCap, limbCap, phaseCap, radical_height]
  unfold Path.ClearanceChecked clearanceChecked
  change (path a).inverseRootTwoCap < trajectory.parametersQ.depth ∧
    2 * (path a).rationalCap ^ 2 < (trajectory.parametersQ.depth - (path a).inverseRootTwoCap) ^ 2
  rw [parameters_eq, rational, radical]
  change (0 : ℚ) < 1 ∧ 2 * |a| ^ 2 < (1 - 0) ^ 2
  refine ⟨by norm_num, ?_⟩
  have sq : |a| ^ 2 ≤ (1 / 8 : ℚ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) small 2
  linarith

/-- Exact interval integration of the cubic-area weak load on the linear
height history. The time normalization retains the physical factor `D`. -/
theorem linear_lidBlind_moment (q : Parameters) (hh : q.physical.1.depth = 1)
    (hk : q.fundamental = 1) (D a b : ℝ) :
    D * (∫ θ in (0 : ℝ)..1, lidBlindGraphLoad q (a * θ) b - lidBlindLidLoad q b) =
      D * (a * b / Real.sqrt 2) * (1 / 2 + a ^ 2 / 4 - a ^ 4 / 6 + 5 * a ^ 6 / 16) := by
  have load (θ : ℝ) : lidBlindGraphLoad q (a * θ) b - lidBlindLidLoad q b =
      (a * b / Real.sqrt 2) * (θ ^ 1 + a ^ 2 * θ ^ 3 - a ^ 4 * θ ^ 5 +
        (5 * a ^ 6 / 2) * θ ^ 7) := by
    obtain ⟨_, lid, graph⟩ := lid_invisible_transverse_test q hh hk (a * θ) b
    rw [lid, graph]
    ring
  simp_rw [load, intervalIntegral.integral_const_mul]
  let f₁ := fun θ : ℝ => θ ^ 1
  let f₃ := fun θ : ℝ => a ^ 2 * θ ^ 3
  let f₅ := fun θ : ℝ => a ^ 4 * θ ^ 5
  let f₇ := fun θ : ℝ => (5 * a ^ 6 / 2) * θ ^ 7
  have h₁ : Continuous f₁ := by unfold f₁; fun_prop
  have h₃ : Continuous f₃ := by unfold f₃; fun_prop
  have h₅ : Continuous f₅ := by unfold f₅; fun_prop
  have h₇ : Continuous f₇ := by unfold f₇; fun_prop
  change D * ((a * b / Real.sqrt 2) * ∫ θ in (0 : ℝ)..1, (f₁ + f₃ - f₅ + f₇) θ) = _
  have add₁₃ : (∫ θ in (0 : ℝ)..1, (f₁ + f₃) θ) =
      (∫ θ in (0 : ℝ)..1, f₁ θ) + (∫ θ in (0 : ℝ)..1, f₃ θ) :=
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₃.intervalIntegrable _ _)
  have sub₅ : (∫ θ in (0 : ℝ)..1, (f₁ + f₃ - f₅) θ) =
      (∫ θ in (0 : ℝ)..1, (f₁ + f₃) θ) - (∫ θ in (0 : ℝ)..1, f₅ θ) :=
    intervalIntegral.integral_sub ((h₁.add h₃).intervalIntegrable _ _) (h₅.intervalIntegrable _ _)
  have add₇ : (∫ θ in (0 : ℝ)..1, (f₁ + f₃ - f₅ + f₇) θ) =
      (∫ θ in (0 : ℝ)..1, (f₁ + f₃ - f₅) θ) + (∫ θ in (0 : ℝ)..1, f₇ θ) :=
    intervalIntegral.integral_add (((h₁.add h₃).sub h₅).intervalIntegrable _ _) (h₇.intervalIntegrable _ _)
  rw [add₇, sub₅, add₁₃]
  norm_num [f₁, f₃, f₅, f₇, intervalIntegral.integral_const_mul, integral_pow, integral_id]
  ring

private theorem lid_mean (θ : ℝ) : basisMean trajectory false lidBlindIndex θ = lidBlindLidLoad p 1 := by
  change normalizedMean trajectory.parameters (fun x =>
    1 * ∑ i, trajectory.applied θ x i * Projection.indexedBasis trajectory.parameters lidBlindIndex 0 x i) = _
  simp only [one_mul, physical_parameters, trajectory_applied, lidBlindLidLoad]

private theorem graph_mean (a : ℚ) (θ : ℝ) :
    (path a).graphMean lidBlindIndex θ = lidBlindGraphLoad p ((a : ℝ) * θ) 1 := by
  change normalizedMean trajectory.parameters (fun x =>
    GraphMechanical.areaPolynomial (GraphStress.slopeSquare (GraphStress.heightGradient ((path a).graph θ) x)) *
      ∑ i, trajectory.applied θ x i * Projection.indexedBasis trajectory.parameters lidBlindIndex
        ((path a).graph θ x) x i) = _
  rw [path_graph, trajectory_applied, physical_parameters]
  rfl

theorem crossed_impulse (a : ℚ) : (path a).sourceImpulse lidBlindIndex =
    ((a : ℝ) / Real.sqrt 2) * (1 / 2 + (a : ℝ) ^ 2 / 4 - (a : ℝ) ^ 4 / 6 + 5 * (a : ℝ) ^ 6 / 16) := by
  change (trajectory.duration : ℝ) * (∫ θ in (0 : ℝ)..1, (path a).graphMean lidBlindIndex θ) -
    lidMoment trajectory lidBlindIndex 0 = _
  simp only [lidMoment, moment, Fin.val_zero, pow_zero, one_mul]
  rw [← mul_sub, ← intervalIntegral.integral_sub (((path a).graphMean_continuous _).intervalIntegrable _ _)
    ((basisMean_continuous _ _ _).intervalIntegrable _ _)]
  simp_rw [graph_mean, lid_mean]
  simpa only [duration_eq, Rat.cast_one, mul_one, one_mul] using
    linear_lidBlind_moment p depth_one fundamental_one 1 (a : ℝ) 1

/-- A flat history has zero excess impulse on every retained row, even with
the original nonzero wind. -/
theorem flat_history_impulse_zero : (path 0).sourceImpulse = 0 := by
  funext k
  have mean (θ : ℝ) : (path 0).graphMean k θ = basisMean trajectory false k θ := by
    have density (x : Horizontal) : (path 0).graphDensity k θ x = basisDensity trajectory false k θ x := by
      change GraphMechanical.areaPolynomial
          (GraphStress.slopeSquare (GraphStress.heightGradient ((path 0).graph θ) x)) *
          (∑ i, trajectory.applied θ x i * Projection.indexedBasis trajectory.parameters k
            ((path 0).graph θ x) x i) =
        1 * ∑ i, trajectory.applied θ x i * Projection.indexedBasis trajectory.parameters k 0 x i
      rw [reference_graph]
      simp [GraphStress.heightGradient, GraphStress.slopeSquare, FreeSurfaceResponseCurl.horizontalPartial,
        GraphMechanical.areaPolynomial]
    change normalizedMean trajectory.parameters ((path 0).graphDensity k θ) =
      normalizedMean trajectory.parameters (basisDensity trajectory false k θ)
    rw [funext density]
  simp only [Path.sourceImpulse, Path.graphMoment, lidMoment, moment, Fin.val_zero, pow_zero, one_mul, mean]
  exact sub_self _

private theorem positive_impulse : 0 < (path (1 / 8)).sourceImpulse lidBlindIndex := by
  rw [crossed_impulse]
  push_cast
  apply mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
  norm_num

/-- The same nonzero Cartesian wind and flat initial height admit two wet
solutions of the original unit cell with different integrated cubic graph
impulses on the diagonal transverse row. -/
theorem same_wind_same_initial_height_different_impulse :
    let reference := path 0
    let carried := path (1 / 8)
    reference.Forced ∧ carried.Forced ∧ reference.wind = carried.wind ∧
      reference.graph 0 = 0 ∧ carried.graph 0 = 0 ∧
      reference.Wet ∧ carried.Wet ∧ trajectory.active lidBlindIndex ∧
      reference.sourceImpulse = 0 ∧
      carried.sourceImpulse lidBlindIndex - reference.sourceImpulse lidBlindIndex =
        (1 / 8 : ℝ) / Real.sqrt 2 *
          (1 / 2 + (1 / 8 : ℝ) ^ 2 / 4 - (1 / 8 : ℝ) ^ 4 / 6 + 5 * (1 / 8 : ℝ) ^ 6 / 16) ∧
      0 < carried.sourceImpulse lidBlindIndex - reference.sourceImpulse lidBlindIndex := by
  refine ⟨path_forced _, path_forced _, rfl, path_initial_graph _, path_initial_graph _,
    (path _).wet_of_clearanceChecked (path_clearance _ (by norm_num)),
    (path _).wet_of_clearanceChecked (path_clearance _ (by norm_num)),
    by change 1 < 2; decide, flat_history_impulse_zero, ?_, ?_⟩
  · rw [flat_history_impulse_zero, Pi.zero_apply, sub_zero, crossed_impulse]
    push_cast
    rfl
  · simpa only [flat_history_impulse_zero, Pi.zero_apply, sub_zero] using positive_impulse

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls
