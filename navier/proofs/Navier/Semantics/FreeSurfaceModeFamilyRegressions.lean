import Navier.Semantics.FreeSurfaceModeFamily

/-! Concrete integer frequencies, both joint phases, and unrestricted vertical data. -/

namespace Navier.Semantics.FreeSurfaceModeFamilyRegressions

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical
open FreeSurfaceCellCertificate FreeSurfaceModeFamily

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def unitX : Frequency := ⟨![1, 0], by
  intro zero
  have first := congrFun zero 0
  norm_num at first⟩

def unitY : Frequency := ⟨![0, 1], by
  intro zero
  have second := congrFun zero 1
  norm_num at second⟩

def diagonal : Frequency := ⟨![1, 1], by
  intro zero
  have first := congrFun zero 0
  norm_num at first⟩

def doubleX : Frequency := ⟨![2, 0], by
  intro zero
  have first := congrFun zero 0
  norm_num at first⟩

theorem unitX_waveNumber : waveNumber unitX = 1 := by
  norm_num [waveNumber, waveSquare, unitX]

theorem unitY_waveNumber : waveNumber unitY = 1 := by
  norm_num [waveNumber, waveSquare, unitY]

theorem diagonal_waveSquare : waveNumber diagonal ^ 2 = 2 := by
  rw [waveNumber_sq]
  norm_num [waveSquare, diagonal]

theorem doubleX_waveSquare : waveNumber doubleX ^ 2 = 4 := by
  rw [waveNumber_sq]
  norm_num [waveSquare, doubleX]

theorem zero_frequency_cannot_enter (k : Frequency) :
    k.wavevector ≠ 0 ∧ 0 < waveNumber k ∧ waveNumber k ^ 2 ≠ 0 :=
  ⟨k.nonzero, waveNumber_pos k, pow_ne_zero 2 (waveNumber_ne_zero k)⟩

theorem complete_all_mode_carriers (p : Point) (k : Frequency) :
    CompleteSpace (H p k) ∧ CompleteSpace (V p k) := ⟨H_complete p k, V_complete p k⟩

theorem both_unit_directions_recover_primary_maps (p : FreeSurfaceHilbert.AdmittedPoint) :
    massMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX = FreeSurfaceHilbert.massMap p ∧
      strainMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX = FreeSurfaceHilbert.strainMap p ∧
      massMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY = FreeSurfaceHilbert.massMap p ∧
      strainMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY = FreeSurfaceHilbert.strainMap p :=
  ⟨massMap_unit p unitX unitX_waveNumber, strainMap_unit p unitX unitX_waveNumber,
    massMap_unit p unitY unitY_waveNumber, strainMap_unit p unitY unitY_waveNumber⟩

theorem both_unit_directions_preserve_joint_energy_data (p : FreeSurfaceHilbert.AdmittedPoint) (d b : Fin 2 → L2) :
    energyUnit p unitX unitX_waveNumber (energyData (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX d b) = FreeSurfaceHilbert.energyData p d b ∧
      energyUnit p unitY unitY_waveNumber (energyData (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY d b) = FreeSurfaceHilbert.energyData p d b := by
  constructor
  · apply PiLp.ext
    intro i
    exact scalarEnergyUnit_coordinates p unitX unitX_waveNumber _
  · apply PiLp.ext
    intro i
    exact scalarEnergyUnit_coordinates p unitY unitY_waveNumber _

theorem unit_bridge_commutes_with_actual_inclusion_and_trace (p : FreeSurfaceHilbert.AdmittedPoint)
    (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) :
    energyUnit p unitY unitY_waveNumber (inclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY v) =
      FreeSurfaceHilbert.inclusion p (formUnit p unitY unitY_waveNumber v) ∧
      FreeSurfaceHilbert.normalTrace p (energyUnit p unitY unitY_waveNumber u) = normalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY u :=
  ⟨inclusion_unit p unitY unitY_waveNumber v, normalTrace_unit p unitY unitY_waveNumber u⟩

theorem diagonal_longitudinal_reciprocal_mass (p : Point) (a : L2) :
    ‖massMap p diagonal (WithLp.toLp 2 ![a, (0 : L2)])‖ ^ 2 =
      (p.1.density * p.1.depth) * ‖K a‖ ^ 2 + (p.1.density / (2 * p.1.depth)) * ‖a‖ ^ 2 := by
  rw [massMap_norm_sq, diagonal_waveSquare]
  simp

theorem doubleX_longitudinal_reciprocal_mass (p : Point) (a : L2) :
    ‖massMap p doubleX (WithLp.toLp 2 ![a, (0 : L2)])‖ ^ 2 =
      (p.1.density * p.1.depth) * ‖K a‖ ^ 2 + (p.1.density / (4 * p.1.depth)) * ‖a‖ ^ 2 := by
  rw [massMap_norm_sq, doubleX_waveSquare]
  simp

theorem diagonal_transverse_frequency_factor (p : Point) (b : L2) :
    ‖strainMap p diagonal (WithLp.toLp 2 ![(0 : L2), b])‖ ^ 2 =
      (p.1.viscosity / p.1.depth) * ‖b‖ ^ 2 + (p.1.viscosity * 2 * p.1.depth) * ‖K b‖ ^ 2 := by
  rw [strainMap_norm_sq, diagonal_waveSquare]
  simp

theorem doubleX_transverse_frequency_factor (p : Point) (b : L2) :
    ‖strainMap p doubleX (WithLp.toLp 2 ![(0 : L2), b])‖ ^ 2 =
      (p.1.viscosity / p.1.depth) * ‖b‖ ^ 2 + (p.1.viscosity * 4 * p.1.depth) * ‖K b‖ ^ 2 := by
  rw [strainMap_norm_sq, doubleX_waveSquare]
  simp

theorem higher_mode_restoring_weights_are_not_primary_kappa (p : Point) :
    restoringWeight p diagonal = p.1.density * p.1.gravity + 2 * p.1.surfaceTension ∧
      restoringWeight p doubleX = p.1.density * p.1.gravity + 4 * p.1.surfaceTension := by
  simp only [restoringWeight, diagonal_waveSquare, doubleX_waveSquare]
  constructor <;> ring

theorem arbitrary_transverse_tail_is_retained (p : Point) (k : Frequency)
    (d b : Fin 2 → L2) (i : Fin 2) :
    transverseValue p k (energyData p k d b) i = b i ∧
      verticalValue p k (energyData p k d b) i 0 = 0 := by
  constructor
  · change (massCoordinates p k).symm (energyData p k d b i) 1 = _
    rw [energyData_coordinates]
    rfl
  · exact verticalValue_bottom p k _ i

theorem signed_joint_normal_trace_ignores_transverse (p : Point) (b : Fin 2 → L2) :
    normalTrace p diagonal (energyData p diagonal ![one, -one] b) = WithLp.toLp 2 ![(1 : ℝ), -1] := by
  apply PiLp.ext
  intro i
  rw [normalTrace_energyData]
  fin_cases i <;> simp [trace_one]

theorem pure_transverse_normal_trace_is_zero (p : Point) (k : Frequency) (b : Fin 2 → L2) :
    normalTrace p k (energyData p k (fun _ => 0) b) = 0 := by
  apply PiLp.ext
  intro i
  rw [normalTrace_energyData]
  simp

theorem constant_transverse_energy_data_are_outside_form_range (p : Point) :
    energyData p doubleX (fun _ => 0) (fun _ => one) ∉ (inclusion p doubleX).range := by
  rintro ⟨v, same⟩
  let d := (strainCoordinates p doubleX).symm (v 0)
  have decoded : FreeSurfaceHilbert.primitiveData d = WithLp.toLp 2 ![(0 : L2), one] := by
    apply (massCoordinates p doubleX).injective
    exact congrArg (fun u : H p doubleX => u 0) same
  have constant : K (d 1) = one := congrArg (fun x : Data => x 1) decoded
  exact one_not_range_K ⟨d 1, constant⟩

theorem all_mode_form_inclusions_are_dense_and_proper (p : Point) (k : Frequency) :
    DenseRange (inclusion p k) ∧ Function.Injective (inclusion p k) ∧
      ¬Function.Surjective (inclusion p k) :=
  ⟨inclusion_dense p k, inclusion_injective p k, inclusion_not_surjective p k⟩

theorem both_unit_directions_identify_physical_state_norm (p : FreeSurfaceHilbert.AdmittedPoint)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (v : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (eta : PhaseVector) :
    stateNormSq (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX u eta =
      ‖FreeSurfaceStateSpace.encodeState p (energyUnit p unitX unitX_waveNumber u) eta‖ ^ 2 ∧
      stateNormSq (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY v eta =
      ‖FreeSurfaceStateSpace.encodeState p (energyUnit p unitY unitY_waveNumber v) eta‖ ^ 2 :=
  ⟨stateNormSq_unit p unitX unitX_waveNumber u eta, stateNormSq_unit p unitY unitY_waveNumber v eta⟩

section PublicValueGuards

example : Point = FreeSurfacePhysical.PositivePoint := rfl

example : Data = FreeSurfaceHilbert.Data := rfl

example (wave : Fin 2 → ℤ) (nonzero : wave ≠ 0) :
    (Frequency.mk wave nonzero).wavevector = wave := rfl

example (k : Frequency) :
    waveSquare k = (k.wavevector 0 : ℝ) ^ 2 + (k.wavevector 1 : ℝ) ^ 2 := rfl

example (k : Frequency) : waveNumber k = Real.sqrt (waveSquare k) := rfl

example (p : Point) (k : Frequency) :
    restoringWeight p k = p.1.density * p.1.gravity + p.1.surfaceTension * waveNumber k ^ 2 := rfl

example (p : Point) (k : Frequency) (d : Data) :
    massMap p k d = WithLp.toLp 2 ![
      Real.sqrt (p.1.density * p.1.depth) • K (d 0),
      Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • d 0,
      Real.sqrt (p.1.density * p.1.depth) • d 1] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

example (p : Point) (k : Frequency) (d : Data) :
    strainMap p k d = WithLp.toLp 2 ![
      Real.sqrt (4 * p.1.viscosity / p.1.depth) • K (d 0),
      Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) •
        (d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))),
      Real.sqrt (p.1.viscosity / p.1.depth) • d 1,
      Real.sqrt (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) • K (d 1)] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

example (p : Point) (k : Frequency) :
    massLower p k = (Real.sqrt (p.1.density / (waveNumber k ^ 2 * p.1.depth)))⁻¹ +
      (Real.sqrt (p.1.density * p.1.depth))⁻¹ := rfl

example (p : Point) (k : Frequency) :
    strainLower p k = (Real.sqrt (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)))⁻¹ +
      (waveNumber k * p.1.depth) ^ 2 * (Real.sqrt (4 * p.1.viscosity / p.1.depth))⁻¹ +
      (Real.sqrt (p.1.viscosity / p.1.depth))⁻¹ := rfl

example (p : Point) (k : Frequency) : ScalarH p k = (massMap p k).range := rfl

example (p : Point) (k : Frequency) : ScalarV p k = (strainMap p k).range := rfl

example (p : Point) (k : Frequency) (d : Data) :
    (massCoordinates p k d).val = massMap p k d := rfl

example (p : Point) (k : Frequency) (d : Data) :
    (strainCoordinates p k d).val = strainMap p k d := rfl

example (p : Point) (k : Frequency) : H p k = PiLp 2 (fun _ : Fin 2 => ScalarH p k) := rfl

example (p : Point) (k : Frequency) : V p k = PiLp 2 (fun _ : Fin 2 => ScalarV p k) := rfl

example (p : Point) (k : Frequency) (v : ScalarV p k) :
    scalarInclusion p k v = massCoordinates p k
      (FreeSurfaceHilbert.primitiveData ((strainCoordinates p k).symm v)) := rfl

example (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    inclusion p k v i = scalarInclusion p k (v i) := rfl

example (p : Point) (k : Frequency) (u : ScalarH p k) :
    scalarTrace p k u = trace ((massCoordinates p k).symm u 0) := rfl

example (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    normalTrace p k u i = scalarTrace p k (u i) := rfl

example (p : Point) (k : Frequency) (d b : Fin 2 → L2) (i : Fin 2) :
    energyData p k d b i = massCoordinates p k (WithLp.toLp 2 ![d i, b i]) := rfl

example (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) (y : ℝ) :
    verticalValue p k u i y = primitive ((massCoordinates p k).symm (u i) 0) y := rfl

example (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    transverseValue p k u i = (massCoordinates p k).symm (u i) 1 := rfl

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : ScalarH (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    scalarEnergyUnit p k unit u = FreeSurfaceHilbert.massCoordinates p ((massCoordinates (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k).symm u) := rfl

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v : ScalarV (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    scalarFormUnit p k unit v = FreeSurfaceHilbert.strainCoordinates p ((strainCoordinates (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k).symm v) := rfl

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (i : Fin 2) :
    energyUnit p k unit u i = scalarEnergyUnit p k unit (u i) := rfl

example (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (i : Fin 2) :
    formUnit p k unit v i = scalarFormUnit p k unit (v i) := rfl

example (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    stateNormSq p k u eta = ‖u‖ ^ 2 + restoringWeight p k * ‖eta‖ ^ 2 := rfl

example : unitX.wavevector = ![1, 0] := rfl

example : unitY.wavevector = ![0, 1] := rfl

example : diagonal.wavevector = ![1, 1] := rfl

example : doubleX.wavevector = ![2, 0] := rfl

end PublicValueGuards

section PublicStatementGuards

universe u

set_option linter.unusedVariables false

example : Type :=
  @Navier.Semantics.FreeSurfaceModeFamily.Point

example : Type :=
  @Navier.Semantics.FreeSurfaceModeFamily.Data

example : Type :=
  @Navier.Semantics.FreeSurfaceModeFamily.Frequency

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.waveSquare

example : ∀ (k : Frequency),
    0 < waveSquare k :=
  @Navier.Semantics.FreeSurfaceModeFamily.waveSquare_pos

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.waveNumber

example : ∀ (k : Frequency),
    0 < waveNumber k :=
  @Navier.Semantics.FreeSurfaceModeFamily.waveNumber_pos

example : ∀ (k : Frequency),
    waveNumber k ^ 2 = waveSquare k :=
  @Navier.Semantics.FreeSurfaceModeFamily.waveNumber_sq

example : ∀ (k : Frequency),
    waveNumber k ≠ 0 :=
  @Navier.Semantics.FreeSurfaceModeFamily.waveNumber_ne_zero

example : Navier.Semantics.FreeSurfaceModeFamily.Point → Navier.Semantics.FreeSurfaceModeFamily.Frequency → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.restoringWeight

example : ∀ (p : Point) (k : Frequency),
    0 < restoringWeight p k :=
  @Navier.Semantics.FreeSurfaceModeFamily.restoringWeight_pos

example : ∀ (p : Point) (k : Frequency) (unit : waveNumber k = 1),
    restoringWeight p k = FreeSurfacePhysical.kappa p.1 :=
  @Navier.Semantics.FreeSurfaceModeFamily.restoringWeight_unit

example : Navier.Semantics.FreeSurfaceModeFamily.Point →
  Navier.Semantics.FreeSurfaceModeFamily.Frequency →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) Navier.Semantics.FreeSurfaceModeFamily.Data
      (PiLp.{0, 0} 2 fun _ : Fin 3 => ↥Navier.Semantics.FreeSurfaceVertical.L2) :=
  @Navier.Semantics.FreeSurfaceModeFamily.massMap

example : Navier.Semantics.FreeSurfaceModeFamily.Point →
  Navier.Semantics.FreeSurfaceModeFamily.Frequency →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) Navier.Semantics.FreeSurfaceModeFamily.Data
      (PiLp.{0, 0} 2 fun _ : Fin 4 => ↥Navier.Semantics.FreeSurfaceVertical.L2) :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainMap

example : ∀ (p : Point) (k : Frequency) (a b : Data),
    inner ℝ (massMap p k a) (massMap p k b) =
      (p.1.density * p.1.depth) * inner ℝ (K (a 0)) (K (b 0)) +
        (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * inner ℝ (a 0) (b 0) +
        (p.1.density * p.1.depth) * inner ℝ (a 1) (b 1) :=
  @Navier.Semantics.FreeSurfaceModeFamily.massMap_inner

example : ∀ (p : Point) (k : Frequency) (a b : Data),
    inner ℝ (strainMap p k a) (strainMap p k b) =
      (4 * p.1.viscosity / p.1.depth) * inner ℝ (K (a 0)) (K (b 0)) +
        (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
          inner ℝ (a 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (a 0)))
            (b 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (b 0))) +
        (p.1.viscosity / p.1.depth) * inner ℝ (a 1) (b 1) +
        (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * inner ℝ (K (a 1)) (K (b 1)) :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainMap_inner

example : ∀ (p : Point) (k : Frequency) (d : Data),
    ‖massMap p k d‖ ^ 2 = (p.1.density * p.1.depth) * ‖K (d 0)‖ ^ 2 +
      (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * ‖d 0‖ ^ 2 +
      (p.1.density * p.1.depth) * ‖d 1‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamily.massMap_norm_sq

example : ∀ (p : Point) (k : Frequency) (d : Data),
    ‖strainMap p k d‖ ^ 2 = (4 * p.1.viscosity / p.1.depth) * ‖K (d 0)‖ ^ 2 +
      (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) *
        ‖d 0 + (waveNumber k * p.1.depth) ^ 2 • K (K (d 0))‖ ^ 2 +
      (p.1.viscosity / p.1.depth) * ‖d 1‖ ^ 2 +
      (p.1.viscosity * waveNumber k ^ 2 * p.1.depth) * ‖K (d 1)‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainMap_norm_sq

example : Navier.Semantics.FreeSurfaceModeFamily.Point → Navier.Semantics.FreeSurfaceModeFamily.Frequency → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.massLower

example : ∀ (p : Point) (k : Frequency),
    0 < massLower p k :=
  @Navier.Semantics.FreeSurfaceModeFamily.massLower_pos

example : ∀ (p : Point) (k : Frequency) (d : Data),
    ‖d‖ ≤ massLower p k * ‖massMap p k d‖ :=
  @Navier.Semantics.FreeSurfaceModeFamily.massMap_lower

example : Navier.Semantics.FreeSurfaceModeFamily.Point → Navier.Semantics.FreeSurfaceModeFamily.Frequency → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainLower

example : ∀ (p : Point) (k : Frequency),
    0 < strainLower p k :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainLower_pos

example : ∀ (p : Point) (k : Frequency) (d : Data),
    ‖d‖ ≤ strainLower p k * ‖strainMap p k d‖ :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainMap_lower

example : ∀ (p : Point) (k : Frequency),
    AntilipschitzWith ⟨massLower p k, (massLower_pos p k).le⟩ (massMap p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.massMap_antilipschitz

example : ∀ (p : Point) (k : Frequency),
    AntilipschitzWith ⟨strainLower p k, (strainLower_pos p k).le⟩ (strainMap p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainMap_antilipschitz

example : Navier.Semantics.FreeSurfaceModeFamily.Point →
  Navier.Semantics.FreeSurfaceModeFamily.Frequency →
    Submodule.{0, 0} ℝ (PiLp.{0, 0} 2 fun _ : Fin 3 => ↥Navier.Semantics.FreeSurfaceVertical.L2) :=
  @Navier.Semantics.FreeSurfaceModeFamily.ScalarH

example : Navier.Semantics.FreeSurfaceModeFamily.Point →
  Navier.Semantics.FreeSurfaceModeFamily.Frequency →
    Submodule.{0, 0} ℝ (PiLp.{0, 0} 2 fun _ : Fin 4 => ↥Navier.Semantics.FreeSurfaceVertical.L2) :=
  @Navier.Semantics.FreeSurfaceModeFamily.ScalarV

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    ContinuousLinearEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) Navier.Semantics.FreeSurfaceModeFamily.Data
      ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.massCoordinates

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    ContinuousLinearEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) Navier.Semantics.FreeSurfaceModeFamily.Data
      ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates

example : ∀ (p : Point) (k : Frequency) (d : Data),
    ‖massCoordinates p k d‖ = ‖massMap p k d‖ :=
  @Navier.Semantics.FreeSurfaceModeFamily.massCoordinates_norm

example : ∀ (p : Point) (k : Frequency) (d : Data),
    ‖strainCoordinates p k d‖ = ‖strainMap p k d‖ :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates_norm

example : Navier.Semantics.FreeSurfaceModeFamily.Point → Navier.Semantics.FreeSurfaceModeFamily.Frequency → Type :=
  @Navier.Semantics.FreeSurfaceModeFamily.H

example : Navier.Semantics.FreeSurfaceModeFamily.Point → Navier.Semantics.FreeSurfaceModeFamily.Frequency → Type :=
  @Navier.Semantics.FreeSurfaceModeFamily.V

example : ∀ (p : Point) (k : Frequency),
    CompleteSpace (H p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.H_complete

example : ∀ (p : Point) (k : Frequency),
    CompleteSpace (V p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.V_complete

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV p k)
      ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion

example : ∀ (p : Point) (k : Frequency) (d : Data),
    scalarInclusion p k (strainCoordinates p k d) =
      massCoordinates p k (FreeSurfaceHilbert.primitiveData d) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_coordinates

example : ∀ (p : Point) (k : Frequency),
    Function.Injective (scalarInclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_injective

example : ∀ (p : Point) (k : Frequency),
    DenseRange (scalarInclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_dense

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Navier.Semantics.FreeSurfaceModeFamily.V p k)
      (Navier.Semantics.FreeSurfaceModeFamily.H p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.inclusion

example : ∀ (p : Point) (k : Frequency),
    Function.Injective (inclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.inclusion_injective

example : ∀ (p : Point) (k : Frequency),
    DenseRange (inclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.inclusion_dense

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH p k) ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarTrace

example : ∀ (p : Point) (k : Frequency) (d : Data),
    scalarTrace p k (massCoordinates p k d) = trace (d 0) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarTrace_coordinates

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Navier.Semantics.FreeSurfaceModeFamily.H p k)
      Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  @Navier.Semantics.FreeSurfaceModeFamily.normalTrace

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    (Fin 2 → ↥Navier.Semantics.FreeSurfaceVertical.L2) →
      (Fin 2 → ↥Navier.Semantics.FreeSurfaceVertical.L2) → Navier.Semantics.FreeSurfaceModeFamily.H p k :=
  @Navier.Semantics.FreeSurfaceModeFamily.energyData

example : ∀ (p : Point) (k : Frequency) (d transverse : Fin 2 → L2) (i : Fin 2),
    (massCoordinates p k).symm (energyData p k d transverse i) = WithLp.toLp 2 ![d i, transverse i] :=
  @Navier.Semantics.FreeSurfaceModeFamily.energyData_coordinates

example : ∀ (p : Point) (k : Frequency) (d transverse : Fin 2 → L2) (i : Fin 2),
    normalTrace p k (energyData p k d transverse) i = trace (d i) :=
  @Navier.Semantics.FreeSurfaceModeFamily.normalTrace_energyData

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) → Navier.Semantics.FreeSurfaceModeFamily.H p k → Fin 2 → ℝ → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.verticalValue

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    Navier.Semantics.FreeSurfaceModeFamily.H p k → Fin 2 → ↥Navier.Semantics.FreeSurfaceVertical.L2 :=
  @Navier.Semantics.FreeSurfaceModeFamily.transverseValue

example : ∀ (p : Point) (k : Frequency) (u : H p k) (i : Fin 2),
    verticalValue p k u i 0 = 0 :=
  @Navier.Semantics.FreeSurfaceModeFamily.verticalValue_bottom

example : ∀ (p : Point) (k : Frequency) (u : H p k) (i : Fin 2),
    normalTrace p k u i = verticalValue p k u i 1 :=
  @Navier.Semantics.FreeSurfaceModeFamily.normalTrace_verticalValue

example : ∀ (p : Point) (k : Frequency),
    ¬Function.Surjective (inclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeFamily.inclusion_not_surjective

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1),
    massMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k = FreeSurfaceHilbert.massMap p :=
  @Navier.Semantics.FreeSurfaceModeFamily.massMap_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1),
    strainMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k = FreeSurfaceHilbert.strainMap p :=
  @Navier.Semantics.FreeSurfaceModeFamily.strainMap_unit

example : (p : FreeSurfaceHilbert.AdmittedPoint) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) 1 →
      LinearIsometryEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarH (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k)
        ↥(Navier.Semantics.FreeSurfaceHilbert.ScalarH p) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarEnergyUnit

example : (p : FreeSurfaceHilbert.AdmittedPoint) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) 1 →
      LinearIsometryEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) ↥(Navier.Semantics.FreeSurfaceModeFamily.ScalarV (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k)
        ↥(Navier.Semantics.FreeSurfaceHilbert.ScalarV p) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarFormUnit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (d : Data),
    scalarEnergyUnit p k unit (massCoordinates (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k d) = FreeSurfaceHilbert.massCoordinates p d :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarEnergyUnit_coordinates

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (d : Data),
    scalarFormUnit p k unit (strainCoordinates (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k d) = FreeSurfaceHilbert.strainCoordinates p d :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarFormUnit_coordinates

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v : ScalarV (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    scalarEnergyUnit p k unit (scalarInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k v) =
      FreeSurfaceHilbert.scalarInclusion p (scalarFormUnit p k unit v) :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : ScalarH (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceHilbert.scalarTrace p (scalarEnergyUnit p k unit u) = scalarTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k u :=
  @Navier.Semantics.FreeSurfaceModeFamily.scalarTrace_unit

example : (p : FreeSurfaceHilbert.AdmittedPoint) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) 1 →
      LinearIsometryEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Navier.Semantics.FreeSurfaceModeFamily.H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k)
        (Navier.Semantics.FreeSurfaceHilbert.H p) :=
  @Navier.Semantics.FreeSurfaceModeFamily.energyUnit

example : (p : FreeSurfaceHilbert.AdmittedPoint) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber k) 1 →
      LinearIsometryEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Navier.Semantics.FreeSurfaceModeFamily.V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k)
        (Navier.Semantics.FreeSurfaceHilbert.V p) :=
  @Navier.Semantics.FreeSurfaceModeFamily.formUnit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    energyUnit p k unit (inclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k v) = FreeSurfaceHilbert.inclusion p (formUnit p k unit v) :=
  @Navier.Semantics.FreeSurfaceModeFamily.inclusion_unit

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k),
    FreeSurfaceHilbert.normalTrace p (energyUnit p k unit u) = normalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k u :=
  @Navier.Semantics.FreeSurfaceModeFamily.normalTrace_unit

example : (p : Navier.Semantics.FreeSurfaceModeFamily.Point) →
  (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) →
    Navier.Semantics.FreeSurfaceModeFamily.H p k → Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector → ℝ :=
  @Navier.Semantics.FreeSurfaceModeFamily.stateNormSq

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (eta : PhaseVector),
    stateNormSq (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k u eta = ‖FreeSurfaceStateSpace.encodeState p (energyUnit p k unit u) eta‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamily.stateNormSq_unit

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX

example : waveNumber unitX = 1 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX_waveNumber

example : waveNumber unitY = 1 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY_waveNumber

example : waveNumber diagonal ^ 2 = 2 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_waveSquare

example : waveNumber doubleX ^ 2 = 4 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_waveSquare

example : ∀ (k : Frequency),
    k.wavevector ≠ 0 ∧ 0 < waveNumber k ∧ waveNumber k ^ 2 ≠ 0 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.zero_frequency_cannot_enter

example : ∀ (p : Point) (k : Frequency),
    CompleteSpace (H p k) ∧ CompleteSpace (V p k) :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.complete_all_mode_carriers

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint),
    massMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX = FreeSurfaceHilbert.massMap p ∧
      strainMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX = FreeSurfaceHilbert.strainMap p ∧
      massMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY = FreeSurfaceHilbert.massMap p ∧
      strainMap (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY = FreeSurfaceHilbert.strainMap p :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_recover_primary_maps

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint) (d b : Fin 2 → L2),
    energyUnit p unitX unitX_waveNumber (energyData (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX d b) = FreeSurfaceHilbert.energyData p d b ∧
      energyUnit p unitY unitY_waveNumber (energyData (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY d b) = FreeSurfaceHilbert.energyData p d b :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_preserve_joint_energy_data

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (v : V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY),
    energyUnit p unitY unitY_waveNumber (inclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY v) =
      FreeSurfaceHilbert.inclusion p (formUnit p unitY unitY_waveNumber v) ∧
      FreeSurfaceHilbert.normalTrace p (energyUnit p unitY unitY_waveNumber u) = normalTrace (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY u :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.unit_bridge_commutes_with_actual_inclusion_and_trace

example : ∀ (p : Point) (a : L2),
    ‖massMap p diagonal (WithLp.toLp 2 ![a, (0 : L2)])‖ ^ 2 =
      (p.1.density * p.1.depth) * ‖K a‖ ^ 2 + (p.1.density / (2 * p.1.depth)) * ‖a‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_longitudinal_reciprocal_mass

example : ∀ (p : Point) (a : L2),
    ‖massMap p doubleX (WithLp.toLp 2 ![a, (0 : L2)])‖ ^ 2 =
      (p.1.density * p.1.depth) * ‖K a‖ ^ 2 + (p.1.density / (4 * p.1.depth)) * ‖a‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_longitudinal_reciprocal_mass

example : ∀ (p : Point) (b : L2),
    ‖strainMap p diagonal (WithLp.toLp 2 ![(0 : L2), b])‖ ^ 2 =
      (p.1.viscosity / p.1.depth) * ‖b‖ ^ 2 + (p.1.viscosity * 2 * p.1.depth) * ‖K b‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_transverse_frequency_factor

example : ∀ (p : Point) (b : L2),
    ‖strainMap p doubleX (WithLp.toLp 2 ![(0 : L2), b])‖ ^ 2 =
      (p.1.viscosity / p.1.depth) * ‖b‖ ^ 2 + (p.1.viscosity * 4 * p.1.depth) * ‖K b‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_transverse_frequency_factor

example : ∀ (p : Point),
    restoringWeight p diagonal = p.1.density * p.1.gravity + 2 * p.1.surfaceTension ∧
      restoringWeight p doubleX = p.1.density * p.1.gravity + 4 * p.1.surfaceTension :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.higher_mode_restoring_weights_are_not_primary_kappa

example : ∀ (p : Point) (k : Frequency)
    (d b : Fin 2 → L2) (i : Fin 2),
    transverseValue p k (energyData p k d b) i = b i ∧
      verticalValue p k (energyData p k d b) i 0 = 0 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.arbitrary_transverse_tail_is_retained

example : ∀ (p : Point) (b : Fin 2 → L2),
    normalTrace p diagonal (energyData p diagonal ![one, -one] b) = WithLp.toLp 2 ![(1 : ℝ), -1] :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.signed_joint_normal_trace_ignores_transverse

example : ∀ (p : Point) (k : Frequency) (b : Fin 2 → L2),
    normalTrace p k (energyData p k (fun _ => 0) b) = 0 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.pure_transverse_normal_trace_is_zero

example : ∀ (p : Point),
    energyData p doubleX (fun _ => 0) (fun _ => one) ∉ (inclusion p doubleX).range :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.constant_transverse_energy_data_are_outside_form_range

example : ∀ (p : Point) (k : Frequency),
    DenseRange (inclusion p k) ∧ Function.Injective (inclusion p k) ∧
      ¬Function.Surjective (inclusion p k) :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.all_mode_form_inclusions_are_dense_and_proper

example : ∀ (p : FreeSurfaceHilbert.AdmittedPoint)
    (u : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX) (v : H (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY) (eta : PhaseVector),
    stateNormSq (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitX u eta =
      ‖FreeSurfaceStateSpace.encodeState p (energyUnit p unitX unitX_waveNumber u) eta‖ ^ 2 ∧
      stateNormSq (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) unitY v eta =
      ‖FreeSurfaceStateSpace.encodeState p (energyUnit p unitY unitY_waveNumber v) eta‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_identify_physical_state_norm

example : Navier.Semantics.FreeSurfaceModeFamily.Frequency → Fin 2 → ℤ :=
  @Navier.Semantics.FreeSurfaceModeFamily.Frequency.wavevector

example : ∀ k : Frequency, k.wavevector ≠ 0 :=
  @Navier.Semantics.FreeSurfaceModeFamily.Frequency.nonzero

example : (wavevector : Fin 2 → ℤ) → Ne.{1} wavevector 0 → Navier.Semantics.FreeSurfaceModeFamily.Frequency :=
  @Navier.Semantics.FreeSurfaceModeFamily.Frequency.mk

example : {motive : Navier.Semantics.FreeSurfaceModeFamily.Frequency → Sort u} →
  ((wavevector : Fin 2 → ℤ) →
      (nonzero : Ne.{1} wavevector 0) → motive { wavevector := wavevector, nonzero := nonzero }) →
    (t : Navier.Semantics.FreeSurfaceModeFamily.Frequency) → motive t :=
  @Navier.Semantics.FreeSurfaceModeFamily.Frequency.rec

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceModeFamilyRegressions

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Point

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Data

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Frequency' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Frequency

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveSquare

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveSquare_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveSquare_pos

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveNumber

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveNumber_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveNumber_pos

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveNumber_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveNumber_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveNumber_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveNumber_ne_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.restoringWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.restoringWeight

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.restoringWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.restoringWeight_pos

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.restoringWeight_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.restoringWeight_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massMap

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainMap

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massMap_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massMap_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainMap_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainMap_inner

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massMap_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massMap_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainMap_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainMap_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massLower

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massLower_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massLower_pos

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massMap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massMap_lower

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainLower

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainLower_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainLower_pos

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainMap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainMap_lower

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massMap_antilipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massMap_antilipschitz

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainMap_antilipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainMap_antilipschitz

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.ScalarH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.ScalarH

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.ScalarV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.ScalarV

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massCoordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massCoordinates_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massCoordinates_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainCoordinates_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.H

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.V

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.H_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.H_complete

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.V_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.V_complete

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_injective

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_dense

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.inclusion

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.inclusion_injective

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.inclusion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.inclusion_dense

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarTrace_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarTrace_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.normalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.normalTrace

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.energyData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.energyData

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.energyData_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.energyData_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.normalTrace_energyData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.normalTrace_energyData

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.verticalValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.verticalValue

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.transverseValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.transverseValue

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.verticalValue_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.verticalValue_bottom

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.normalTrace_verticalValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.normalTrace_verticalValue

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.inclusion_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.inclusion_not_surjective

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.massMap_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.massMap_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.strainMap_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.strainMap_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarEnergyUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarEnergyUnit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarFormUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarFormUnit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarEnergyUnit_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarEnergyUnit_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarFormUnit_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarFormUnit_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarInclusion_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.scalarTrace_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.scalarTrace_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.energyUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.energyUnit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.formUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.formUnit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.inclusion_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.inclusion_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.normalTrace_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.normalTrace_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.stateNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.stateNormSq

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.stateNormSq_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.stateNormSq_unit

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX_waveNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX_waveNumber

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY_waveNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY_waveNumber

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_waveSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_waveSquare

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_waveSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_waveSquare

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.zero_frequency_cannot_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.zero_frequency_cannot_enter

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.complete_all_mode_carriers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.complete_all_mode_carriers

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_recover_primary_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_recover_primary_maps

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_preserve_joint_energy_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_preserve_joint_energy_data

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.unit_bridge_commutes_with_actual_inclusion_and_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.unit_bridge_commutes_with_actual_inclusion_and_trace

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_longitudinal_reciprocal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_longitudinal_reciprocal_mass

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_longitudinal_reciprocal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_longitudinal_reciprocal_mass

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_transverse_frequency_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.diagonal_transverse_frequency_factor

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_transverse_frequency_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.doubleX_transverse_frequency_factor

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.higher_mode_restoring_weights_are_not_primary_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.higher_mode_restoring_weights_are_not_primary_kappa

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.arbitrary_transverse_tail_is_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.arbitrary_transverse_tail_is_retained

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.signed_joint_normal_trace_ignores_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.signed_joint_normal_trace_ignores_transverse

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.pure_transverse_normal_trace_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.pure_transverse_normal_trace_is_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.constant_transverse_energy_data_are_outside_form_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.constant_transverse_energy_data_are_outside_form_range

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.all_mode_form_inclusions_are_dense_and_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.all_mode_form_inclusions_are_dense_and_proper

/-- info: 'Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_identify_physical_state_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamilyRegressions.both_unit_directions_identify_physical_state_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Frequency.wavevector' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Frequency.wavevector

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Frequency.nonzero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Frequency.nonzero

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Frequency.mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Frequency.mk

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.Frequency.rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.Frequency.rec
