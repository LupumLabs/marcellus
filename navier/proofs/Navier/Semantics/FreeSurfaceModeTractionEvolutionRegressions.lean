import Navier.Semantics.FreeSurfaceModeTractionEvolution
import Navier.Semantics.FreeSurfaceModeTractionRegressions
import Navier.Semantics.FreeSurfaceModeEvolutionHistoryRegressions

/-! Physical traction histories with arbitrary kinetic transverse data and actual modal calls. -/

namespace Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpace FreeSurfaceModeStateSpaceRegressions
open FreeSurfaceModeTraction FreeSurfaceModeTractionRegressions FreeSurfaceModeTractionEvolution
open FreeSurfaceModeEvolutionHistory
open FreeSurfaceHilbertDiscreteHistoryRegressions (unequalSteps)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertTimeReconstruction (finish)
open MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Constant transverse kinetic data are permitted even though no form lift exists. -/
def roughTransverseInitial (p : Point) : X p doubleX :=
  encodeState p doubleX (energyData p doubleX (fun _ => 0) (fun _ => one)) 0

theorem rough_transverse_initial_is_not_a_form_lift (p : Point) :
    physicalHeight p doubleX (roughTransverseInitial p) = 0 ∧
      transverseValue p doubleX (velocity p doubleX (roughTransverseInitial p)) 0 = one ∧
      stateLongitudinal p doubleX (roughTransverseInitial p) = 0 ∧
      roughTransverseInitial p ∉ (stateInclusion p doubleX).range := by
  refine ⟨encodeState_physicalHeight _ _ _ _, ?_, stateLongitudinal_transverse_energyData _ _ _, ?_⟩
  · exact (arbitrary_transverse_tail_is_retained p doubleX (fun _ => 0) (fun _ => one) 0).1
  · rintro ⟨w, same⟩
    apply constant_transverse_energy_data_are_outside_form_range p
    exact ⟨formVelocity p doubleX w, congrArg (velocity p doubleX) same⟩

theorem nonform_initial_data_use_the_actual_resolvent_projection (p : Point)
    (h : ℝ) (positive : 0 < h) (n l t : PhaseVector) :
    stateFormLongitudinal p doubleX
      (FreeSurfaceModeResolvent.resolvent p doubleX h positive (roughTransverseInitial p)
        (tractionLoad p doubleX n l t)) =
      FreeSurfaceModeResolvent.resolvent p doubleX h positive 0
        (longitudinalLoadPullback p doubleX (tractionLoad p doubleX n l t)) := by
  rw [resolvent_longitudinal, (rough_transverse_initial_is_not_a_form_lift p).2.2.1]

theorem unequal_physical_steps_are_successive_actual_calls (p : Point) (k : Frequency)
    (n l t : Fin 2 → PhaseVector) (initial : X p k) :
    state p k unequalSteps (fun i => tractionLoad p k (n i) (l i) (t i)) initial 2 (by omega) =
      FreeSurfaceModeResolvent.stateStep p k 3 (by norm_num)
        (FreeSurfaceModeResolvent.stateStep p k 1 (by norm_num) initial
          (tractionLoad p k (n 0) (l 0) (t 0))) (tractionLoad p k (n 1) (l 1) (t 1)) := by
  have loads : (fun i => tractionLoad p k (n i) (l i) (t i)) =
      ![tractionLoad p k (n 0) (l 0) (t 0), tractionLoad p k (n 1) (l 1) (t 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [loads]
  exact FreeSurfaceModeEvolutionHistoryRegressions.two_unequal_modal_steps_are_successive_committed_calls
    p k _ _ initial

theorem empty_physical_history_keeps_arbitrary_kinetic_initial_data (p : Point) (k : Frequency)
    (h : Fin 0 → {r : ℝ // 0 < r}) (n l t : Fin 0 → PhaseVector) (initial : X p k) :
    state p k h (fun i => tractionLoad p k (n i) (l i) (t i)) initial 0 (by omega) = initial ∧
      physicalHeight p k (state p k h (fun i => tractionLoad p k (n i) (l i) (t i)) initial 0
        (by omega)) = physicalHeight p k initial ∧
      work p k h (fun i => tractionLoad p k (n i) (l i) (t i)) initial 0 (by omega) = 0 ∧
      loadEnergy p k h (fun i => tractionLoad p k (n i) (l i) (t i)) 0 (by omega) = 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [work, FreeSurfaceHilbertDiscreteHistory.work]
  · simp [loadEnergy, FreeSurfaceHilbertDiscreteHistory.loadEnergy]

theorem pressure_equilibrium_uses_both_nonzero_restoring_weights :
    restoringWeight nominalPoint diagonal = 3 ∧ restoringWeight nominalPoint doubleX = 5 ∧
      pressureHeight nominalPoint diagonal (WithLp.toLp 2 ![(3 : ℝ), -6]) = WithLp.toLp 2 ![(1 : ℝ), -2] ∧
      pressureHeight nominalPoint doubleX (WithLp.toLp 2 ![(5 : ℝ), -10]) = WithLp.toLp 2 ![(1 : ℝ), -2] := by
  have diagonalWeight : restoringWeight nominalPoint diagonal = 3 := by
    rw [restoringWeight, diagonal_waveSquare]
    norm_num [nominalPoint]
  have doubleWeight : restoringWeight nominalPoint doubleX = 5 := by
    rw [restoringWeight, doubleX_waveSquare]
    norm_num [nominalPoint]
  refine ⟨diagonalWeight, doubleWeight, ?_, ?_⟩
  · rw [pressureHeight, diagonalWeight]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num
  · rw [pressureHeight, doubleWeight]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num

theorem unequal_pressure_history_preserves_both_signed_heights :
    physicalHeight nominalPoint diagonal
      (state nominalPoint diagonal unequalSteps
        (fun _ => FreeSurfaceModeTraction.normalLoad nominalPoint diagonal (WithLp.toLp 2 ![(3 : ℝ), -6]))
        (pressureState nominalPoint diagonal (WithLp.toLp 2 ![(3 : ℝ), -6])) 2 (by omega)) =
          WithLp.toLp 2 ![(1 : ℝ), -2] ∧
      physicalHeight nominalPoint doubleX
        (state nominalPoint doubleX unequalSteps
          (fun _ => FreeSurfaceModeTraction.normalLoad nominalPoint doubleX (WithLp.toLp 2 ![(5 : ℝ), -10]))
          (pressureState nominalPoint doubleX (WithLp.toLp 2 ![(5 : ℝ), -10])) 2 (by omega)) =
            WithLp.toLp 2 ![(1 : ℝ), -2] := by
  constructor
  · rw [pressure_history_physicalHeight]
    exact pressure_equilibrium_uses_both_nonzero_restoring_weights.2.2.1
  · rw [pressure_history_physicalHeight]
    exact pressure_equilibrium_uses_both_nonzero_restoring_weights.2.2.2

theorem nonform_transverse_initial_all_positive_steps_and_forcings (p : Point) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (t : Fin steps → PhaseVector) (m : ℕ) (bound : m ≤ steps) :
    roughTransverseInitial p ∉ (stateInclusion p doubleX).range ∧
      stateLongitudinal p doubleX (state p doubleX h
        (tractionHistoryLoad p doubleX (fun _ => 0) (fun _ => 0) t) (roughTransverseInitial p) m bound) = 0 ∧
      physicalHeight p doubleX (state p doubleX h
        (tractionHistoryLoad p doubleX (fun _ => 0) (fun _ => 0) t) (roughTransverseInitial p) m bound) = 0 :=
  ⟨(rough_transverse_initial_is_not_a_form_lift p).2.2.2,
    transverse_traction_history p doubleX h t (fun _ => one) m bound⟩

theorem unequal_transverse_changes_preserve_height_with_common_normal_and_shear
    (p : Point) (n l t s : Fin 2 → PhaseVector) (d : Fin 2 → L2) (eta : PhaseVector) :
    physicalHeight p doubleX
      (state p doubleX unequalSteps (tractionHistoryLoad p doubleX n l t)
        (encodeState p doubleX (energyData p doubleX d (fun _ => one)) eta) 2 (by omega)) =
      physicalHeight p doubleX
        (state p doubleX unequalSteps (tractionHistoryLoad p doubleX n l s)
          (encodeState p doubleX (energyData p doubleX d (fun _ => -one)) eta) 2 (by omega)) :=
  history_physicalHeight_transverse_independent p doubleX unequalSteps n l t s d
    (fun _ => one) (fun _ => -one) eta 2 (by omega)

theorem unequal_transverse_forcing_keeps_the_half_energy_budget
    (initial : X nonunitDepthPoint doubleX) :
    let loads := tractionHistoryLoad nonunitDepthPoint doubleX (fun _ : Fin 2 => 0)
      (fun _ => 0) (fun _ => transversePhases)
    stateNormSq nonunitDepthPoint doubleX
        (velocity nonunitDepthPoint doubleX (state nonunitDepthPoint doubleX unequalSteps loads initial 2 (by omega)))
        (physicalHeight nonunitDepthPoint doubleX (state nonunitDepthPoint doubleX unequalSteps loads initial 2 (by omega))) +
      incrementEnergy nonunitDepthPoint doubleX unequalSteps loads initial 2 (by omega) ≤
        stateNormSq nonunitDepthPoint doubleX (velocity nonunitDepthPoint doubleX initial)
          (physicalHeight nonunitDepthPoint doubleX initial) + 34 := by
  have frequency : waveNumber doubleX = 2 := by
    nlinarith [doubleX_waveSquare, waveNumber_pos doubleX]
  have bound := traction_history_energy_increment_bound nonunitDepthPoint doubleX unequalSteps
    (fun _ => 0) (fun _ => 0) (fun _ => transversePhases) initial 2 (by omega)
  norm_num [Fin.sum_univ_two, unequalSteps, nonunitDepthPoint, frequency,
    PiLp.norm_sq_eq_of_L2, transversePhases] at bound
  exact bound

theorem unequal_physical_history_keeps_both_anchors_and_negative_defect (p : Point) (k : Frequency)
    (n l t : Fin 2 → PhaseVector) (initial : X p k) (a : ℝ) :
    (∫ time, FreeSurfaceModeWeakEnergy.formPivot p k
        (rightForm p k unequalSteps (tractionHistoryLoad p k n l t) initial a time)
        ∂timeMeasure a (finish unequalSteps a)) +
      (∫ time, (time - a + 1) • stepDual p k unequalSteps (tractionHistoryLoad p k n l t) initial a time
        ∂timeMeasure a (finish unequalSteps a)) =
      (5 : ℝ) • pivot p k (state p k unequalSteps (tractionHistoryLoad p k n l t) initial 2 (by omega)) -
        pivot p k initial -
        (∫ time, defect p k unequalSteps (tractionHistoryLoad p k n l t) initial a time
          ∂timeMeasure a (finish unequalSteps a)) := by
  have identity := traction_history_boundary_formula p k unequalSteps n l t initial a
    (fun time => time - a + 1) (by fun_prop)
  have derivative : deriv (fun time : ℝ => time - a + 1) = fun _ => 1 := by
    funext time
    exact (((hasDerivAt_id time).sub_const a).add_const 1).deriv
  have endTime : finish unequalSteps a = a + 4 := by
    change a + (∑ i : Fin 2, (unequalSteps i).1) = a + 4
    rw [Fin.sum_univ_two]
    norm_num [unequalSteps]
  have finalValue : finish unequalSteps a - a + 1 = 5 := by
    rw [endTime]
    ring
  have initialValue : a - a + 1 = 1 := by ring
  rw [derivative, finalValue, initialValue] at identity
  simpa only [one_smul] using identity

section PublicValueGuards

example (p : Point) : roughTransverseInitial p =
    encodeState p doubleX (energyData p doubleX (fun _ => 0) (fun _ => one)) 0 := rfl

example (d : Data) : dataLongitudinal d 0 = d 0 := rfl
example (d : Data) : dataLongitudinal d 1 = 0 := rfl

example (p : Point) (k : Frequency) (u : ScalarH p k) :
    scalarEnergyLongitudinal p k u = massCoordinates p k (dataLongitudinal ((massCoordinates p k).symm u)) := rfl

example (p : Point) (k : Frequency) (v : ScalarV p k) :
    scalarFormLongitudinal p k v = strainCoordinates p k (dataLongitudinal ((strainCoordinates p k).symm v)) := rfl

example (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    energyLongitudinal p k u i = scalarEnergyLongitudinal p k (u i) := rfl

example (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    formLongitudinal p k v i = scalarFormLongitudinal p k (v i) := rfl

example (p : Point) (k : Frequency) (x : X p k) :
    velocity p k (stateLongitudinal p k x) = energyLongitudinal p k (velocity p k x) := rfl

example (p : Point) (k : Frequency) (x : X p k) :
    heightEnergy p k (stateLongitudinal p k x) = heightEnergy p k x := rfl

example (p : Point) (k : Frequency) (w : W p k) :
    formVelocity p k (stateFormLongitudinal p k w) = formLongitudinal p k (formVelocity p k w) := rfl

example (p : Point) (k : Frequency) (w : W p k) :
    formHeightEnergy p k (stateFormLongitudinal p k w) = formHeightEnergy p k w := rfl

example (p : Point) (k : Frequency) (f : StrongDual ℝ (V p k)) (v : V p k) :
    longitudinalLoadPullback p k f v = f (formLongitudinal p k v) := rfl

example (p : Point) (k : Frequency) (n : PhaseVector) :
    pressureHeight p k n = (restoringWeight p k)⁻¹ • n := rfl

example (p : Point) (k : Frequency) (n : PhaseVector) :
    pressureState p k n = encodeState p k 0 (pressureHeight p k n) := rfl

example (p : Point) (k : Frequency) (n : PhaseVector) :
    pressureForm p k n = encodeForm p k 0 (pressureHeight p k n) := rfl

example (p : Point) (k : Frequency) {steps : ℕ} (n l t : Fin steps → PhaseVector) (i : Fin steps) :
    tractionHistoryLoad p k n l t i = tractionLoad p k (n i) (l i) (t i) := rfl

end PublicValueGuards


section PublicStatementGuards

example :
    Navier.Semantics.FreeSurfaceModeFamily.Data →L[ℝ] Navier.Semantics.FreeSurfaceModeFamily.Data :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal

example :
    ∀ (d : Navier.Semantics.FreeSurfaceModeFamily.Data),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
            Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
          d =
        WithLp.toLp (2 : ENNReal)
          ![d.ofLp (0 : Fin (2 : ℕ)),
            (0 : (fun (_x : Fin (2 : ℕ)) => ↥Navier.Semantics.FreeSurfaceVertical.L2) (0 : Fin (2 : ℕ)))] :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_apply

example :
    ∀ (d : Navier.Semantics.FreeSurfaceModeFamily.Data),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
            Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
              Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
            d) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
            Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
          d :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_idempotent

example :
    ∀ (d : Navier.Semantics.FreeSurfaceModeFamily.Data),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
            Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
          ((Navier.Semantics.FreeSurfaceHilbert.primitiveData :
              Navier.Semantics.FreeSurfaceHilbert.Data → Navier.Semantics.FreeSurfaceHilbert.Data)
            d) =
        (Navier.Semantics.FreeSurfaceHilbert.primitiveData :
            Navier.Semantics.FreeSurfaceHilbert.Data → Navier.Semantics.FreeSurfaceHilbert.Data)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
              Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
            d) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_primitive

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) →L[ℝ] ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) →L[ℝ] ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (d : Navier.Semantics.FreeSurfaceModeFamily.Data),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal p k :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k))
          ((Navier.Semantics.FreeSurfaceModeFamily.massCoordinates p k :
              Navier.Semantics.FreeSurfaceModeFamily.Data → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k))
            d) =
        (Navier.Semantics.FreeSurfaceModeFamily.massCoordinates p k :
            Navier.Semantics.FreeSurfaceModeFamily.Data → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k))
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
              Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
            d) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal_coordinates

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (d : Navier.Semantics.FreeSurfaceModeFamily.Data),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal p k :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k))
          ((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k :
              Navier.Semantics.FreeSurfaceModeFamily.Data → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k))
            d) =
        (Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k :
            Navier.Semantics.FreeSurfaceModeFamily.Data → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k))
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
              Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
            d) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal_coordinates

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeFamily.H p k →L[ℝ] Navier.Semantics.FreeSurfaceModeFamily.H p k :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeFamily.V p k →L[ℝ] Navier.Semantics.FreeSurfaceModeFamily.V p k :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
              u).ofLp
          i =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal p k :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k))
          (u.ofLp i) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
              v).ofLp
          i =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal p k :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k))
          (v.ofLp i) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            u) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          u :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_idempotent

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
          v :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_idempotent

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u v : ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k)),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal p k :
              ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k))
            u)
          v =
        Inner.inner ℝ u
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal p k :
              ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k))
            v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal_inner

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v w : ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k)),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal p k :
              ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k))
            v)
          w =
        Inner.inner ℝ v
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal p k :
              ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k))
            w) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal_inner

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u v : Navier.Semantics.FreeSurfaceModeFamily.H p k),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            u)
          v =
        Inner.inner ℝ u
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_inner

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v w : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v)
          w =
        Inner.inner ℝ v
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            w) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_inner

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            u)
          (u -
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
              u) =
        (0 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_orthogonal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v)
          (v -
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
              v) =
        (0 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_orthogonal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeFamily.inclusion p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.inclusion_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k),
      (Navier.Semantics.FreeSurfaceModeFamily.normalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            u) =
        (Navier.Semantics.FreeSurfaceModeFamily.normalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          u :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.normalTrace_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (d transverse : Fin (2 : ℕ) → ↥Navier.Semantics.FreeSurfaceVertical.L2),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          (Navier.Semantics.FreeSurfaceModeFamily.energyData p k d transverse) =
        Navier.Semantics.FreeSurfaceModeFamily.energyData p k d fun (_x : Fin (2 : ℕ)) =>
          (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_energyData

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeStateSpace.X p k →L[ℝ] Navier.Semantics.FreeSurfaceModeStateSpace.X p k :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceModeStateSpace.W p k →L[ℝ] Navier.Semantics.FreeSurfaceModeStateSpace.W p k :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            _x) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_velocity

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.heightEnergy p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          _x :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_heightEnergy

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          _x :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_physicalHeight

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            w) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
          ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            w) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_velocity

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            w) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.formHeightEnergy p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          w :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_heightEnergy

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          _x :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_idempotent

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            w) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
          w :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_idempotent

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_x y : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x)
          y =
        Inner.inner ℝ _x
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            y) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_inner

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (z q : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      Inner.inner ℝ
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            z)
          q =
        Inner.inner ℝ z
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            q) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_inner

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            w) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          ((Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            w) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateInclusion_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            u) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          u :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyNormalTrace_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
              v)) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.energyNormalTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyNormalTrace_inclusion_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      ((Navier.Semantics.FreeSurfaceModeStateSpace.pivot p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
                _x) :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          w =
        ((Navier.Semantics.FreeSurfaceModeStateSpace.pivot p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              _x :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            w) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pivot_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (z q : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      ((Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
                z) :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          q =
        ((Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              z :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            q) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.coupledForm_longitudinal

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →L[ℝ]
          StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (f : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)) (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ((Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              f :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          v =
        (f : Navier.Semantics.FreeSurfaceModeFamily.V p k → ℝ)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_apply

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (f : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      ((Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert p k :
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              ((Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                f) :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          w =
        ((Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert p k :
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              f :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
            w) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.momentumInsert_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h) (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
      (f : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
          (Navier.Semantics.FreeSurfaceModeResolvent.resolvent p k h positive _x f) =
        Navier.Semantics.FreeSurfaceModeResolvent.resolvent p k h positive
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            f) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h) (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
      (f : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (Navier.Semantics.FreeSurfaceModeResolvent.stateStep p k h positive _x f) =
        Navier.Semantics.FreeSurfaceModeResolvent.stateStep p k h positive
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            f) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateStep_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {n : ℕ}
      (h : Fin n → { r : ℝ // (0 : ℝ) < r }) (f : Fin n → StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (m : ℕ) (bound : m ≤ n),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) =
        Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
          (fun (i : Fin n) =>
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              (f i))
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            initial)
          m bound :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_state_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {n : ℕ}
      (h : Fin n → { r : ℝ // (0 : ℝ) < r }) (f : Fin n → StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (i : Fin n),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState p k h f initial i) =
        Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState p k h
          (fun (j : Fin n) =>
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              (f j))
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            initial)
          i :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_formState_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {n : ℕ}
      (h : Fin n → { r : ℝ // (0 : ℝ) < r }) (f : Fin n → StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (m : ℕ) (bound : m ≤ n),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
            (fun (i : Fin n) =>
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                (f i))
            ((Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
              initial)
            m bound) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {n : ℕ}
      (h : Fin n → { r : ℝ // (0 : ℝ) < r }) (f g : Fin n → StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
      (_x y : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x =
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            y →
        (∀ (i : Fin n),
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                (f i) =
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                (g i)) →
          ∀ (m : ℕ) (bound : m ≤ n),
            (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h f _x m bound) =
              (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h g y m bound) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_of_longitudinal_eq

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeFamily.massCoordinates p k).symm :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
          (((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
                  Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
                u).ofLp
            i) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
            Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
          (((Navier.Semantics.FreeSurfaceModeFamily.massCoordinates p k).symm :
              ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
            (u.ofLp i)) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_coordinates

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (i : Fin (2 : ℕ)),
      ((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
            ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
          (((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                v).ofLp
            i) =
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal :
            Navier.Semantics.FreeSurfaceModeFamily.Data → Navier.Semantics.FreeSurfaceModeFamily.Data)
          (((Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates p k).symm :
              ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) → Navier.Semantics.FreeSurfaceModeFamily.Data)
            (v.ofLp i)) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_coordinates

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k),
      ‖u‖ ^ (2 : ℕ) =
        ‖(Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
                  Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
                u‖ ^
            (2 : ℕ) +
          ‖u -
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
                    Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
                  u‖ ^
            (2 : ℕ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_norm_split

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      ‖v‖ ^ (2 : ℕ) =
        ‖(Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                v‖ ^
            (2 : ℕ) +
          ‖v -
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
                    Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                  v‖ ^
            (2 : ℕ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_norm_split

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (u : Navier.Semantics.FreeSurfaceModeFamily.H p k) (eta : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k u eta) =
        Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
            u)
          eta :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_encodeState

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k) (eta : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
          (Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm p k v eta) =
        Navier.Semantics.FreeSurfaceModeStateSpace.encodeForm p k
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v)
          eta :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_encodeForm

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency),
      (Navier.Semantics.FreeSurfaceModeFamily.energyData p k
          (fun (_x : Fin (2 : ℕ)) => (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2)) fun (_x : Fin (2 : ℕ)) =>
          (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2)) =
        (0 : Navier.Semantics.FreeSurfaceModeFamily.H p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.energyData_zero

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (transverse : Fin (2 : ℕ) → ↥Navier.Semantics.FreeSurfaceVertical.L2),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
            (Navier.Semantics.FreeSurfaceModeFamily.energyData p k
              (fun (_x : Fin (2 : ℕ)) => (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2)) transverse)
            (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) =
        (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_transverse_energyData

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h),
      Navier.Semantics.FreeSurfaceModeResolvent.resolvent p k h positive
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (0 : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)) =
        (0 : Navier.Semantics.FreeSurfaceModeStateSpace.W p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_zero

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h),
      Navier.Semantics.FreeSurfaceModeResolvent.stateStep p k h positive
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (0 : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)) =
        (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.stateStep_zero

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {n : ℕ}
      (h : Fin n → { r : ℝ // (0 : ℝ) < r }) (m : ℕ) (bound : m ≤ n),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
          (fun (_x : Fin n) => (0 : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)))
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) m bound =
        (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_zero

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h) (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
      (f : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            _x =
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) →
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              f =
            (0 : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)) →
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.W p k)
              (Navier.Semantics.FreeSurfaceModeResolvent.resolvent p k h positive _x f) =
            (0 : Navier.Semantics.FreeSurfaceModeStateSpace.W p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_transverse_invariant

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {n : ℕ}
      (h : Fin n → { r : ℝ // (0 : ℝ) < r }) (f : Fin n → StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            initial =
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) →
        (∀ (i : Fin n),
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                (f i) =
              (0 : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))) →
          ∀ (m : ℕ) (bound : m ≤ n),
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) =
                (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) ∧
              (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) =
                (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_transverse_invariant

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) =
        (Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          v :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.normalVelocityTrace_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) =
        (Navier.Semantics.FreeSurfaceModeTraction.longitudinalPotentialTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          v :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalPotentialTrace_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) =
        (Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          v :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalVelocityTrace_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (v : Navier.Semantics.FreeSurfaceModeFamily.V p k),
      (Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
            Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
            v) =
        (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.transverseVelocityTrace_longitudinal

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
            StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          ((Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            n) =
        (Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_normalLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (l : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
            StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            l) =
        (Navier.Semantics.FreeSurfaceModeTraction.longitudinalLoad p k :
            Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          l :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_longitudinalLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
            StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          ((Navier.Semantics.FreeSurfaceModeTraction.transverseLoad p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            t) =
        (0 : StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k)) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_transverseLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p k :
            StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
          (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k n l t) =
        Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k n l
          (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_tractionLoad

example :
    Navier.Semantics.FreeSurfaceModeFamily.Point →
      Navier.Semantics.FreeSurfaceModeFamily.Frequency →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector → Navier.Semantics.FreeSurfaceModeStateSpace.X p k :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector → Navier.Semantics.FreeSurfaceModeStateSpace.W p k :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n) =
        (0 : Navier.Semantics.FreeSurfaceModeFamily.H p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState_velocity

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n) =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState_physicalHeight

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm p k n) =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm_inclusion

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm p k n) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert p k :
            StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
          ((Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            n) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm_balance

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h) (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      Navier.Semantics.FreeSurfaceModeResolvent.resolvent p k h positive
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n)
          ((Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            n) =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_resolvent

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (h : ℝ)
      (positive : (0 : ℝ) < h) (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      Navier.Semantics.FreeSurfaceModeResolvent.stateStep p k h positive
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n)
          ((Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
            n) =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_stateStep

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r }) (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (m : ℕ)
      (bound : m ≤ steps),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
          (fun (_x : Fin steps) =>
            (Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              n)
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n) m bound =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_state

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r }) (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (i : Fin steps),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState p k h
          (fun (_x : Fin steps) =>
            (Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
              n)
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n) i =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_formState

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r }) (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (m : ℕ)
      (bound : m ≤ steps),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
            (fun (_x : Fin steps) =>
              (Navier.Semantics.FreeSurfaceModeTraction.normalLoad p k :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k))
                n)
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState p k n) m bound) =
        (Navier.Semantics.FreeSurfaceModeFamily.restoringWeight p k)⁻¹ • n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_physicalHeight

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
        {steps : ℕ} →
          (Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) →
            (Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) →
              (Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) →
                Fin steps → StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t s : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (d transverse₀ transverse₁ : Fin (2 : ℕ) → ↥Navier.Semantics.FreeSurfaceVertical.L2)
      (eta : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (m : ℕ) (bound : m ≤ steps),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t)
            (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
              (Navier.Semantics.FreeSurfaceModeFamily.energyData p k d transverse₀) eta)
            m bound) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l s)
            (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
              (Navier.Semantics.FreeSurfaceModeFamily.energyData p k d transverse₁) eta)
            m bound) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_transverse_independent

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r }) (t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (transverse : Fin (2 : ℕ) → ↥Navier.Semantics.FreeSurfaceVertical.L2) (m : ℕ) (bound : m ≤ steps),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeStateSpace.X p k)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k
                (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
                (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) t)
              (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
                (Navier.Semantics.FreeSurfaceModeFamily.energyData p k
                  (fun (_x : Fin (2 : ℕ)) => (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2)) transverse)
                (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
              m bound) =
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) ∧
        (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k
                (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
                (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) t)
              (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
                (Navier.Semantics.FreeSurfaceModeFamily.energyData p k
                  (fun (_x : Fin (2 : ℕ)) => (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2)) transverse)
                (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
              m bound) =
          (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.transverse_traction_history

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r }) (n : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (transverse : Fin (2 : ℕ) → ↥Navier.Semantics.FreeSurfaceVertical.L2) (m : ℕ) (bound : m ≤ steps),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k (fun (_x : Fin steps) => n)
              (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) t)
            (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p k
              (Navier.Semantics.FreeSurfaceModeFamily.energyData p k
                (fun (_x : Fin (2 : ℕ)) => (0 : ↥Navier.Semantics.FreeSurfaceVertical.L2)) transverse)
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight p k n))
            m bound) =
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight p k n :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_height_with_transverse_history

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (m : ℕ) (bound : m ≤ steps),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.work p k h
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound =
        ∑ i : Fin m,
          (↑(h (Fin.castLE bound i)) : ℝ) *
            have v :=
              (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState p k h
                  (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial
                  (Fin.castLE bound i));
            Inner.inner ℝ (n (Fin.castLE bound i))
                  ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                      Navier.Semantics.FreeSurfaceModeFamily.V p k →
                        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                    v) +
                Inner.inner ℝ (l (Fin.castLE bound i))
                  ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                      Navier.Semantics.FreeSurfaceModeFamily.V p k →
                        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                    v) +
              Inner.inner ℝ (t (Fin.castLE bound i))
                ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                    Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_work

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (m : ℕ) (bound : m ≤ steps),
      Navier.Semantics.FreeSurfaceModeFamily.stateNormSq p k
                ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
                    (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound))
                ((Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
                    (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound)) -
              Navier.Semantics.FreeSurfaceModeFamily.stateNormSq p k
                ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
                  initial)
                ((Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  initial) +
            Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound +
          (2 : ℝ) *
            Navier.Semantics.FreeSurfaceModeEvolutionHistory.velocityEnergy p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound =
        (2 : ℝ) *
          ∑ i : Fin m,
            (↑(h (Fin.castLE bound i)) : ℝ) *
              have v :=
                (Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState p k h
                    (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial
                    (Fin.castLE bound i));
              Inner.inner ℝ (n (Fin.castLE bound i))
                    ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                        Navier.Semantics.FreeSurfaceModeFamily.V p k →
                          Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                      v) +
                  Inner.inner ℝ (l (Fin.castLE bound i))
                    ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                        Navier.Semantics.FreeSurfaceModeFamily.V p k →
                          Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                      v) +
                Inner.inner ℝ (t (Fin.castLE bound i))
                  ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                      Navier.Semantics.FreeSurfaceModeFamily.V p k →
                        Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                    v) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_physical_energy_identity

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (m : ℕ) (bound : m ≤ steps),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy p k h
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) m bound ≤
        ∑ i : Fin m,
          (↑(h (Fin.castLE bound i)) : ℝ) *
            ((‖n (Fin.castLE bound i)‖ ^ (2 : ℕ) + ‖l (Fin.castLE bound i)‖ ^ (2 : ℕ)) /
                ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
                  Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) +
              ‖t (Fin.castLE bound i)‖ ^ (2 : ℕ) /
                ((↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
                  Navier.Semantics.FreeSurfaceModeFamily.waveNumber k)) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_loadEnergy_bound

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (m : ℕ) (bound : m ≤ steps),
      Navier.Semantics.FreeSurfaceModeFamily.stateNormSq p k
            ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound))
            ((Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound)) +
          Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy p k h
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial m bound ≤
        Navier.Semantics.FreeSurfaceModeFamily.stateNormSq p k
            ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceModeFamily.H p k)
              initial)
            ((Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              initial) +
          (∑ i : Fin m,
              (↑(h (Fin.castLE bound i)) : ℝ) *
                ((‖n (Fin.castLE bound i)‖ ^ (2 : ℕ) + ‖l (Fin.castLE bound i)‖ ^ (2 : ℕ)) /
                    ((2 : ℝ) * (↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
                      Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) +
                  ‖t (Fin.castLE bound i)‖ ^ (2 : ℕ) /
                    ((↑p : Navier.Semantics.FreeSurfacePhysical.Parameters).viscosity *
                      Navier.Semantics.FreeSurfaceModeFamily.waveNumber k))) /
            (2 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_energy_increment_bound

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (i : Fin steps)
      (w : Navier.Semantics.FreeSurfaceModeStateSpace.W p k),
      (Navier.Semantics.FreeSurfaceModeEvolutionHistory.dualDerivative p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial i :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
          w =
        Inner.inner ℝ (n i)
                ((Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace p k :
                    Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                      Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                    w)) +
              Inner.inner ℝ (l i)
                ((Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace p k :
                    Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                  ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                      Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                    w)) +
            Inner.inner ℝ (t i)
              ((Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace p k :
                  Navier.Semantics.FreeSurfaceModeFamily.V p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
                ((Navier.Semantics.FreeSurfaceModeStateSpace.formVelocity p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.W p k → Navier.Semantics.FreeSurfaceModeFamily.V p k)
                  w)) -
          ((Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.formState p k h
                  (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial i) :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k → ℝ)
            w :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_dualDerivative_balance

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (a time : ℝ),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual p k h
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a time =
        (Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert p k :
              StrongDual ℝ (Navier.Semantics.FreeSurfaceModeFamily.V p k) →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepLoad p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) a time) -
          (Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm p k :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
                StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
            (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm p k h
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a time) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_step_balance

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) {steps : ℕ}
      (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (a : ℝ) (θ : ℝ → ℝ),
      ContDiff ℝ (1 : WithTop ℕ∞) θ →
        ∫ (time : ℝ),
              deriv θ time •
                (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
                      StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm p k h
                    (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a
                    time) ∂Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish h a) +
            ∫ (time : ℝ),
              θ time •
                Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual p k h
                  (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a
                  time ∂Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish h a) =
          θ (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish h a) •
                (Navier.Semantics.FreeSurfaceModeStateSpace.pivot p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                      StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
                  (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
                    (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial steps
                    le_rfl) -
              θ a •
                (Navier.Semantics.FreeSurfaceModeStateSpace.pivot p k :
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                      StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
                  initial -
            ∫ (time : ℝ),
              deriv θ time •
                Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect p k h
                  (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a
                  time ∂Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish h a) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_boundary_formula

example :
    (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
      Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
              Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
            (Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p) =
          (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) ∧
        Navier.Semantics.FreeSurfaceModeFamily.transverseValue p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
              ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity p
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                    Navier.Semantics.FreeSurfaceModeFamily.H p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
                (Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p))
              (0 : Fin (2 : ℕ)) =
            Navier.Semantics.FreeSurfacePrimitive.one ∧
          (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
                (Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p) =
              (0 :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX) ∧
            Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p ∉
              (↑(Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion p
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX) :
                  Navier.Semantics.FreeSurfaceModeStateSpace.W p
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →ₗ[ℝ]
                    Navier.Semantics.FreeSurfaceModeStateSpace.X p
                      Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX).range :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.rough_transverse_initial_is_not_a_form_lift

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (h : ℝ) (positive : (0 : ℝ) < h)
      (n l t : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
            Navier.Semantics.FreeSurfaceModeStateSpace.W p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              Navier.Semantics.FreeSurfaceModeStateSpace.W p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
          (Navier.Semantics.FreeSurfaceModeResolvent.resolvent p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX h
            positive (Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p)
            (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX n l t)) =
        Navier.Semantics.FreeSurfaceModeResolvent.resolvent p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX h
          positive
          (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
          ((Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback p
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
              StrongDual ℝ
                  (Navier.Semantics.FreeSurfaceModeFamily.V p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX) →
                StrongDual ℝ
                  (Navier.Semantics.FreeSurfaceModeFamily.V p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
            (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX n l t)) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.nonform_initial_data_use_the_actual_resolvent_projection

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Fin (2 : ℕ) → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
          (fun (i : Fin (2 : ℕ)) => Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n i) (l i) (t i)) initial
          (2 : ℕ)
          (by omega) =
        Navier.Semantics.FreeSurfaceModeResolvent.stateStep p k (3 : ℝ)
          (Mathlib.Meta.NormNum.isNat_lt_true (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero)
            (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl (3 : ℝ))) (Eq.refl Bool.false))
          (Navier.Semantics.FreeSurfaceModeResolvent.stateStep p k (1 : ℝ)
            (Mathlib.Meta.NormNum.isNat_lt_true (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero)
              (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one) (Eq.refl Bool.false))
            initial
            (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n (0 : Fin (2 : ℕ))) (l (0 : Fin (2 : ℕ)))
              (t (0 : Fin (2 : ℕ)))))
          (Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n (1 : Fin (2 : ℕ))) (l (1 : Fin (2 : ℕ)))
            (t (1 : Fin (2 : ℕ)))) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_physical_steps_are_successive_actual_calls

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (h : Fin (0 : ℕ) → { r : ℝ // (0 : ℝ) < r })
      (n l t : Fin (0 : ℕ) → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k),
      Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
            (fun (i : Fin (0 : ℕ)) => Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n i) (l i) (t i)) initial
            (0 : ℕ)
            (by omega) =
          initial ∧
        (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k h
                (fun (i : Fin (0 : ℕ)) => Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n i) (l i) (t i))
                initial (0 : ℕ)
                (by omega)) =
            (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              initial ∧
          Navier.Semantics.FreeSurfaceModeEvolutionHistory.work p k h
                (fun (i : Fin (0 : ℕ)) => Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n i) (l i) (t i))
                initial (0 : ℕ)
                (by omega) =
              (0 : ℝ) ∧
            Navier.Semantics.FreeSurfaceModeEvolutionHistory.loadEnergy p k h
                (fun (i : Fin (0 : ℕ)) => Navier.Semantics.FreeSurfaceModeTraction.tractionLoad p k (n i) (l i) (t i))
                (0 : ℕ)
                (by omega) =
              (0 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.empty_physical_history_keeps_arbitrary_kinetic_initial_data

example :
    Navier.Semantics.FreeSurfaceModeFamily.restoringWeight
          Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
          Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal =
        (3 : ℝ) ∧
      Navier.Semantics.FreeSurfaceModeFamily.restoringWeight
            Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX =
          (5 : ℝ) ∧
        Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal (WithLp.toLp (2 : ENNReal) ![(3 : ℝ), (-6 : ℝ)]) =
            WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (-2 : ℝ)] ∧
          Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX (WithLp.toLp (2 : ENNReal) ![(5 : ℝ), (-10 : ℝ)]) =
            WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (-2 : ℝ)] :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.pressure_equilibrium_uses_both_nonzero_restoring_weights

example :
    (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal :
            Navier.Semantics.FreeSurfaceModeStateSpace.X Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state
            Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
            (fun (_x : Fin (2 : ℕ)) =>
              (Navier.Semantics.FreeSurfaceModeTraction.normalLoad
                    Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    StrongDual ℝ
                      (Navier.Semantics.FreeSurfaceModeFamily.V
                        Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                        Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal))
                (WithLp.toLp (2 : ENNReal) ![(3 : ℝ), (-6 : ℝ)]))
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal (WithLp.toLp (2 : ENNReal) ![(3 : ℝ), (-6 : ℝ)]))
            (2 : ℕ)
            (by omega)) =
        WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (-2 : ℝ)] ∧
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
            Navier.Semantics.FreeSurfaceModeStateSpace.X Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state
            Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
            (fun (_x : Fin (2 : ℕ)) =>
              (Navier.Semantics.FreeSurfaceModeTraction.normalLoad
                    Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector →
                    StrongDual ℝ
                      (Navier.Semantics.FreeSurfaceModeFamily.V
                        Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
                        Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX))
                (WithLp.toLp (2 : ENNReal) ![(5 : ℝ), (-10 : ℝ)]))
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState
              Navier.Semantics.FreeSurfaceModeStateSpaceRegressions.nominalPoint
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX (WithLp.toLp (2 : ENNReal) ![(5 : ℝ), (-10 : ℝ)]))
            (2 : ℕ)
            (by omega)) =
        WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (-2 : ℝ)] :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_pressure_history_preserves_both_signed_heights

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) {steps : ℕ} (h : Fin steps → { r : ℝ // (0 : ℝ) < r })
      (t : Fin steps → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) (m : ℕ) (bound : m ≤ steps),
      Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p ∉
          (↑(Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX) :
              Navier.Semantics.FreeSurfaceModeStateSpace.W p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →ₗ[ℝ]
                Navier.Semantics.FreeSurfaceModeStateSpace.X p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX).range ∧
        (Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX h
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                  (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
                  (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) t)
                (Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p) m bound) =
            (0 : Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX) ∧
          (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX h
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                  (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
                  (fun (_x : Fin steps) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) t)
                (Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial p) m bound) =
            (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.nonform_transverse_initial_all_positive_steps_and_forcings

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point)
      (n l t s : Fin (2 : ℕ) → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (d : Fin (2 : ℕ) → ↥Navier.Semantics.FreeSurfaceVertical.L2)
      (eta : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX n l t)
            (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
              (Navier.Semantics.FreeSurfaceModeFamily.energyData p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                d fun (_x : Fin (2 : ℕ)) => Navier.Semantics.FreeSurfacePrimitive.one)
              eta)
            (2 : ℕ)
            (by omega)) =
        (Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
            Navier.Semantics.FreeSurfaceModeStateSpace.X p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
              Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
          (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
            (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX n l s)
            (Navier.Semantics.FreeSurfaceModeStateSpace.encodeState p
              Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
              (Navier.Semantics.FreeSurfaceModeFamily.energyData p Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                d fun (_x : Fin (2 : ℕ)) => -Navier.Semantics.FreeSurfacePrimitive.one)
              eta)
            (2 : ℕ)
            (by omega)) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_transverse_changes_preserve_height_with_common_normal_and_shear

example :
    ∀
      (initial :
        Navier.Semantics.FreeSurfaceModeStateSpace.X Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
          Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX),
      have loads :=
        Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad
          Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
          Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
          (fun (_x : Fin (2 : ℕ)) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector))
          (fun (_x : Fin (2 : ℕ)) => (0 : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)) fun (_x : Fin (2 : ℕ)) =>
          Navier.Semantics.FreeSurfaceModeTractionRegressions.transversePhases;
      Navier.Semantics.FreeSurfaceModeFamily.stateNormSq
            Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
            ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeStateSpace.X
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceModeFamily.H
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state
                Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps loads initial (2 : ℕ)
                (by omega)))
            ((Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeStateSpace.X
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state
                Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps loads initial (2 : ℕ)
                (by omega))) +
          Navier.Semantics.FreeSurfaceModeEvolutionHistory.incrementEnergy
            Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps loads initial (2 : ℕ)
            (by omega) ≤
        Navier.Semantics.FreeSurfaceModeFamily.stateNormSq
            Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
            Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX
            ((Navier.Semantics.FreeSurfaceModeStateSpace.velocity
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeStateSpace.X
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceModeFamily.H
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX)
              initial)
            ((Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight
                  Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX :
                Navier.Semantics.FreeSurfaceModeStateSpace.X
                    Navier.Semantics.FreeSurfaceModeTractionRegressions.nonunitDepthPoint
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX →
                  Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
              initial) +
          (34 : ℝ) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_transverse_forcing_keeps_the_half_energy_budget

example :
    ∀ (p : Navier.Semantics.FreeSurfaceModeFamily.Point) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (n l t : Fin (2 : ℕ) → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector)
      (initial : Navier.Semantics.FreeSurfaceModeStateSpace.X p k) (a : ℝ),
      ∫ (time : ℝ),
            (Navier.Semantics.FreeSurfaceModeWeakEnergy.formPivot p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.W p k →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              (Navier.Semantics.FreeSurfaceModeEvolutionHistory.rightForm p k
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a
                time) ∂Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure a
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps a) +
          ∫ (time : ℝ),
            (time - a + (1 : ℝ)) •
              Navier.Semantics.FreeSurfaceModeEvolutionHistory.stepDual p k
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a
                time ∂Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure a
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps a) =
        (5 : ℝ) •
              (Navier.Semantics.FreeSurfaceModeStateSpace.pivot p k :
                  Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                    StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
                (Navier.Semantics.FreeSurfaceModeEvolutionHistory.state p k
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                  (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial (2 : ℕ)
                  (by omega)) -
            (Navier.Semantics.FreeSurfaceModeStateSpace.pivot p k :
                Navier.Semantics.FreeSurfaceModeStateSpace.X p k →
                  StrongDual ℝ (Navier.Semantics.FreeSurfaceModeStateSpace.W p k))
              initial -
          ∫ (time : ℝ),
            Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect p k
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
              (Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad p k n l t) initial a
              time ∂Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure a
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps a) :=
  @Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_physical_history_keeps_both_anchors_and_negative_defect

end PublicStatementGuards

section PublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_idempotent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.dataLongitudinal_primitive

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_idempotent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_idempotent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarEnergyLongitudinal_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.scalarFormLongitudinal_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.inclusion_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.inclusion_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.normalTrace_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.normalTrace_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_energyData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_energyData

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_heightEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_physicalHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_heightEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_heightEnergy

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_idempotent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_idempotent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateInclusion_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateInclusion_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyNormalTrace_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyNormalTrace_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyNormalTrace_inclusion_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyNormalTrace_inclusion_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pivot_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pivot_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.coupledForm_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.coupledForm_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_apply

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.momentumInsert_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.momentumInsert_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateStep_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateStep_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_state_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_state_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_formState_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_formState_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_of_longitudinal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_of_longitudinal_eq

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_norm_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyLongitudinal_norm_split

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_norm_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.formLongitudinal_norm_split

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_encodeState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_encodeState

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_encodeForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateFormLongitudinal_encodeForm

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.energyData_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.energyData_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_transverse_energyData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateLongitudinal_transverse_energyData

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.stateStep_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.stateStep_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_transverse_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.resolvent_transverse_invariant

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_transverse_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_transverse_invariant

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.normalVelocityTrace_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.normalVelocityTrace_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalPotentialTrace_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalPotentialTrace_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalVelocityTrace_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalVelocityTrace_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.transverseVelocityTrace_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.transverseVelocityTrace_longitudinal

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_normalLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_normalLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_longitudinalLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_longitudinalLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_transverseLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_transverseLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_tractionLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.longitudinalLoadPullback_tractionLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState_velocity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState_physicalHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureState_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm_inclusion

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressureForm_balance

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_resolvent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_stateStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_stateStep

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_state

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_formState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_formState

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_physicalHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_history_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.tractionHistoryLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_transverse_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.history_physicalHeight_transverse_independent

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.transverse_traction_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.transverse_traction_history

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_height_with_transverse_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.pressure_height_with_transverse_history

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_work

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_physical_energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_physical_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_loadEnergy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_loadEnergy_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_energy_increment_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_energy_increment_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_dualDerivative_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_dualDerivative_balance

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_step_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_step_balance

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_boundary_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolution.traction_history_boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.roughTransverseInitial

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.rough_transverse_initial_is_not_a_form_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.rough_transverse_initial_is_not_a_form_lift

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.nonform_initial_data_use_the_actual_resolvent_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.nonform_initial_data_use_the_actual_resolvent_projection

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_physical_steps_are_successive_actual_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_physical_steps_are_successive_actual_calls

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.empty_physical_history_keeps_arbitrary_kinetic_initial_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.empty_physical_history_keeps_arbitrary_kinetic_initial_data

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.pressure_equilibrium_uses_both_nonzero_restoring_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.pressure_equilibrium_uses_both_nonzero_restoring_weights

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_pressure_history_preserves_both_signed_heights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_pressure_history_preserves_both_signed_heights

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.nonform_transverse_initial_all_positive_steps_and_forcings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.nonform_transverse_initial_all_positive_steps_and_forcings

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_transverse_changes_preserve_height_with_common_normal_and_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_transverse_changes_preserve_height_with_common_normal_and_shear

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_transverse_forcing_keeps_the_half_energy_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_transverse_forcing_keeps_the_half_energy_budget

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_physical_history_keeps_both_anchors_and_negative_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions.unequal_physical_history_keeps_both_anchors_and_negative_defect

end PublicAxiomGuards

end
end Navier.Semantics.FreeSurfaceModeTractionEvolutionRegressions
