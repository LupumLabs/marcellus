import Navier.Semantics.FreeSurfaceModeEvolutionHistory
import Navier.Semantics.FreeSurfaceModeTraction

/-! Physical modal loads on the actual implicit step and finite histories.
The longitudinal projection keeps the full vertical L2 coordinate and height. -/

namespace Navier.Semantics.FreeSurfaceModeTractionEvolution

open MeasureTheory Set FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeTraction
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertTimeReconstruction (finish)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev dataLongitudinal : Data →L[ℝ] Data := FreeSurfaceHilbert.longitudinalData

theorem dataLongitudinal_apply (d : Data) :
    dataLongitudinal d = WithLp.toLp 2 ![d 0, 0] := FreeSurfaceHilbert.longitudinalData_apply d

theorem dataLongitudinal_idempotent (d : Data) :
    dataLongitudinal (dataLongitudinal d) = dataLongitudinal d := by
  simp only [dataLongitudinal_apply]
  rfl

theorem dataLongitudinal_primitive (d : Data) :
    dataLongitudinal (FreeSurfaceHilbert.primitiveData d) =
      FreeSurfaceHilbert.primitiveData (dataLongitudinal d) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [dataLongitudinal_apply, FreeSurfaceHilbert.primitiveData_apply]

private def phaseMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    PiLp 2 (fun _ : Fin 2 => E) →L[ℝ] PiLp 2 (fun _ : Fin 2 => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => f.comp (PiLp.proj 2 (fun _ : Fin 2 => E) i))

def scalarEnergyLongitudinal (p : Point) (k : Frequency) : ScalarH p k →L[ℝ] ScalarH p k :=
  (massCoordinates p k).toContinuousLinearMap.comp
    (dataLongitudinal.comp (massCoordinates p k).symm.toContinuousLinearMap)

def scalarFormLongitudinal (p : Point) (k : Frequency) : ScalarV p k →L[ℝ] ScalarV p k :=
  (strainCoordinates p k).toContinuousLinearMap.comp
    (dataLongitudinal.comp (strainCoordinates p k).symm.toContinuousLinearMap)

theorem scalarEnergyLongitudinal_coordinates (p : Point) (k : Frequency) (d : Data) :
    scalarEnergyLongitudinal p k (massCoordinates p k d) = massCoordinates p k (dataLongitudinal d) := by
  simp only [scalarEnergyLongitudinal, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

theorem scalarFormLongitudinal_coordinates (p : Point) (k : Frequency) (d : Data) :
    scalarFormLongitudinal p k (strainCoordinates p k d) = strainCoordinates p k (dataLongitudinal d) := by
  simp only [scalarFormLongitudinal, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

def energyLongitudinal (p : Point) (k : Frequency) : H p k →L[ℝ] H p k :=
  phaseMap (scalarEnergyLongitudinal p k)

def formLongitudinal (p : Point) (k : Frequency) : V p k →L[ℝ] V p k :=
  phaseMap (scalarFormLongitudinal p k)

theorem energyLongitudinal_apply (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    energyLongitudinal p k u i = scalarEnergyLongitudinal p k (u i) := rfl

theorem formLongitudinal_apply (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    formLongitudinal p k v i = scalarFormLongitudinal p k (v i) := rfl

theorem energyLongitudinal_idempotent (p : Point) (k : Frequency) (u : H p k) :
    energyLongitudinal p k (energyLongitudinal p k u) = energyLongitudinal p k u := by
  apply PiLp.ext
  intro i
  obtain ⟨d, same⟩ := (massCoordinates p k).surjective (u i)
  simp only [energyLongitudinal_apply, ← same, scalarEnergyLongitudinal_coordinates,
    dataLongitudinal_idempotent]

theorem formLongitudinal_idempotent (p : Point) (k : Frequency) (v : V p k) :
    formLongitudinal p k (formLongitudinal p k v) = formLongitudinal p k v := by
  apply PiLp.ext
  intro i
  obtain ⟨d, same⟩ := (strainCoordinates p k).surjective (v i)
  simp only [formLongitudinal_apply, ← same, scalarFormLongitudinal_coordinates,
    dataLongitudinal_idempotent]

theorem scalarEnergyLongitudinal_inner (p : Point) (k : Frequency) (u v : ScalarH p k) :
    inner ℝ (scalarEnergyLongitudinal p k u) v = inner ℝ u (scalarEnergyLongitudinal p k v) := by
  obtain ⟨a, rfl⟩ := (massCoordinates p k).surjective u
  obtain ⟨b, rfl⟩ := (massCoordinates p k).surjective v
  rw [scalarEnergyLongitudinal_coordinates, scalarEnergyLongitudinal_coordinates]
  change inner ℝ (massMap p k (dataLongitudinal a)) (massMap p k b) =
    inner ℝ (massMap p k a) (massMap p k (dataLongitudinal b))
  rw [massMap_inner, massMap_inner]
  simp [dataLongitudinal_apply]

theorem scalarFormLongitudinal_inner (p : Point) (k : Frequency) (v w : ScalarV p k) :
    inner ℝ (scalarFormLongitudinal p k v) w = inner ℝ v (scalarFormLongitudinal p k w) := by
  obtain ⟨a, rfl⟩ := (strainCoordinates p k).surjective v
  obtain ⟨b, rfl⟩ := (strainCoordinates p k).surjective w
  rw [scalarFormLongitudinal_coordinates, scalarFormLongitudinal_coordinates]
  change inner ℝ (strainMap p k (dataLongitudinal a)) (strainMap p k b) =
    inner ℝ (strainMap p k a) (strainMap p k (dataLongitudinal b))
  rw [strainMap_inner, strainMap_inner]
  simp [dataLongitudinal_apply]

theorem energyLongitudinal_inner (p : Point) (k : Frequency) (u v : H p k) :
    inner ℝ (energyLongitudinal p k u) v = inner ℝ u (energyLongitudinal p k v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => scalarEnergyLongitudinal_inner p k (u i) (v i))

theorem formLongitudinal_inner (p : Point) (k : Frequency) (v w : V p k) :
    inner ℝ (formLongitudinal p k v) w = inner ℝ v (formLongitudinal p k w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => scalarFormLongitudinal_inner p k (v i) (w i))

theorem energyLongitudinal_orthogonal (p : Point) (k : Frequency) (u : H p k) :
    inner ℝ (energyLongitudinal p k u) (u - energyLongitudinal p k u) = 0 := by
  rw [energyLongitudinal_inner, map_sub, energyLongitudinal_idempotent, sub_self, inner_zero_right]

theorem formLongitudinal_orthogonal (p : Point) (k : Frequency) (v : V p k) :
    inner ℝ (formLongitudinal p k v) (v - formLongitudinal p k v) = 0 := by
  rw [formLongitudinal_inner, map_sub, formLongitudinal_idempotent, sub_self, inner_zero_right]

theorem inclusion_longitudinal (p : Point) (k : Frequency) (v : V p k) :
    inclusion p k (formLongitudinal p k v) = energyLongitudinal p k (inclusion p k v) := by
  apply PiLp.ext
  intro i
  obtain ⟨d, same⟩ := (strainCoordinates p k).surjective (v i)
  change scalarInclusion p k (scalarFormLongitudinal p k (v i)) =
    scalarEnergyLongitudinal p k (scalarInclusion p k (v i))
  rw [← same, scalarFormLongitudinal_coordinates, scalarInclusion_coordinates,
    scalarInclusion_coordinates, scalarEnergyLongitudinal_coordinates, dataLongitudinal_primitive]

theorem normalTrace_longitudinal (p : Point) (k : Frequency) (u : H p k) :
    normalTrace p k (energyLongitudinal p k u) = normalTrace p k u := by
  apply PiLp.ext
  intro i
  obtain ⟨d, same⟩ := (massCoordinates p k).surjective (u i)
  change scalarTrace p k (scalarEnergyLongitudinal p k (u i)) = scalarTrace p k (u i)
  rw [← same, scalarEnergyLongitudinal_coordinates, scalarTrace_coordinates, scalarTrace_coordinates]
  rw [dataLongitudinal_apply]
  rfl

theorem energyLongitudinal_energyData (p : Point) (k : Frequency) (d transverse : Fin 2 → L2) :
    energyLongitudinal p k (energyData p k d transverse) = energyData p k d (fun _ => 0) := by
  apply PiLp.ext
  intro i
  change scalarEnergyLongitudinal p k (massCoordinates p k (WithLp.toLp 2 ![d i, transverse i])) = _
  rw [scalarEnergyLongitudinal_coordinates, dataLongitudinal_apply]
  rfl

def stateLongitudinal (p : Point) (k : Frequency) : X p k →L[ℝ] X p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (StateComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => (energyLongitudinal p k).comp (velocity p k) | true => heightEnergy p k))

def stateFormLongitudinal (p : Point) (k : Frequency) : W p k →L[ℝ] W p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => (formLongitudinal p k).comp (formVelocity p k) | true => formHeightEnergy p k))

theorem stateLongitudinal_velocity (p : Point) (k : Frequency) (x : X p k) :
    velocity p k (stateLongitudinal p k x) = energyLongitudinal p k (velocity p k x) := rfl

theorem stateLongitudinal_heightEnergy (p : Point) (k : Frequency) (x : X p k) :
    heightEnergy p k (stateLongitudinal p k x) = heightEnergy p k x := rfl

theorem stateLongitudinal_physicalHeight (p : Point) (k : Frequency) (x : X p k) :
    physicalHeight p k (stateLongitudinal p k x) = physicalHeight p k x := rfl

theorem stateFormLongitudinal_velocity (p : Point) (k : Frequency) (w : W p k) :
    formVelocity p k (stateFormLongitudinal p k w) = formLongitudinal p k (formVelocity p k w) := rfl

theorem stateFormLongitudinal_heightEnergy (p : Point) (k : Frequency) (w : W p k) :
    formHeightEnergy p k (stateFormLongitudinal p k w) = formHeightEnergy p k w := rfl

theorem stateLongitudinal_idempotent (p : Point) (k : Frequency) (x : X p k) :
    stateLongitudinal p k (stateLongitudinal p k x) = stateLongitudinal p k x := by
  apply state_ext p k
  · simp only [stateLongitudinal_velocity, energyLongitudinal_idempotent]
  · rfl

theorem stateFormLongitudinal_idempotent (p : Point) (k : Frequency) (w : W p k) :
    stateFormLongitudinal p k (stateFormLongitudinal p k w) = stateFormLongitudinal p k w := by
  apply form_ext p k
  · simp only [stateFormLongitudinal_velocity, formLongitudinal_idempotent]
  · rfl

theorem stateLongitudinal_inner (p : Point) (k : Frequency) (x y : X p k) :
    inner ℝ (stateLongitudinal p k x) y = inner ℝ x (stateLongitudinal p k y) := by
  rw [state_inner, state_inner, stateLongitudinal_velocity, stateLongitudinal_velocity,
    stateLongitudinal_heightEnergy, stateLongitudinal_heightEnergy, energyLongitudinal_inner]

theorem stateFormLongitudinal_inner (p : Point) (k : Frequency) (z q : W p k) :
    inner ℝ (stateFormLongitudinal p k z) q = inner ℝ z (stateFormLongitudinal p k q) := by
  rw [form_inner, form_inner, stateFormLongitudinal_velocity, stateFormLongitudinal_velocity,
    stateFormLongitudinal_heightEnergy, stateFormLongitudinal_heightEnergy, formLongitudinal_inner]

theorem stateInclusion_longitudinal (p : Point) (k : Frequency) (w : W p k) :
    stateInclusion p k (stateFormLongitudinal p k w) = stateLongitudinal p k (stateInclusion p k w) := by
  apply state_ext p k
  · exact inclusion_longitudinal p k (formVelocity p k w)
  · rfl

theorem energyNormalTrace_longitudinal (p : Point) (k : Frequency) (u : H p k) :
    energyNormalTrace p k (energyLongitudinal p k u) = energyNormalTrace p k u := by
  rw [energyNormalTrace_apply, energyNormalTrace_apply, normalTrace_longitudinal]

theorem energyNormalTrace_inclusion_longitudinal (p : Point) (k : Frequency) (v : V p k) :
    energyNormalTrace p k (inclusion p k (formLongitudinal p k v)) = energyNormalTrace p k (inclusion p k v) := by
  rw [inclusion_longitudinal, energyNormalTrace_longitudinal]

theorem pivot_longitudinal (p : Point) (k : Frequency) (x : X p k) (w : W p k) :
    pivot p k (stateLongitudinal p k x) w = pivot p k x (stateFormLongitudinal p k w) := by
  rw [pivot_apply, pivot_apply, stateLongitudinal_inner, ← stateInclusion_longitudinal]

theorem coupledForm_longitudinal (p : Point) (k : Frequency) (z q : W p k) :
    coupledForm p k (stateFormLongitudinal p k z) q = coupledForm p k z (stateFormLongitudinal p k q) := by
  rw [coupledForm_apply, coupledForm_apply, stateFormLongitudinal_velocity,
    stateFormLongitudinal_velocity, stateFormLongitudinal_heightEnergy,
    stateFormLongitudinal_heightEnergy, formLongitudinal_inner,
    energyNormalTrace_inclusion_longitudinal, energyNormalTrace_inclusion_longitudinal]

/-- Pullback on the actual velocity-dual space, rather than a form-dual identification. -/
def longitudinalLoadPullback (p : Point) (k : Frequency) :
    StrongDual ℝ (V p k) →L[ℝ] StrongDual ℝ (V p k) :=
  (ContinuousLinearMap.compL ℝ (V p k) (V p k) ℝ).flip (formLongitudinal p k)

theorem longitudinalLoadPullback_apply (p : Point) (k : Frequency)
    (f : StrongDual ℝ (V p k)) (v : V p k) :
    longitudinalLoadPullback p k f v = f (formLongitudinal p k v) := rfl

theorem momentumInsert_longitudinal (p : Point) (k : Frequency)
    (f : StrongDual ℝ (V p k)) (w : W p k) :
    momentumInsert p k (longitudinalLoadPullback p k f) w =
      momentumInsert p k f (stateFormLongitudinal p k w) := rfl

theorem resolvent_longitudinal (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    stateFormLongitudinal p k (FreeSurfaceModeResolvent.resolvent p k h positive x f) =
      FreeSurfaceModeResolvent.resolvent p k h positive (stateLongitudinal p k x)
        (longitudinalLoadPullback p k f) := by
  apply FreeSurfaceModeResolvent.resolvent_unique p k h positive
  ext test
  have equation := congrArg (fun ell : StrongDual ℝ (W p k) => ell (stateFormLongitudinal p k test))
    (FreeSurfaceModeResolvent.resolvent_spec p k h positive x f)
  simpa only [add_apply, smul_apply, smul_eq_mul, stateInclusion_longitudinal,
    pivot_longitudinal, coupledForm_longitudinal, momentumInsert_longitudinal,
    FreeSurfaceModeResolvent.stateStep] using equation

theorem stateStep_longitudinal (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k)) :
    stateLongitudinal p k (FreeSurfaceModeResolvent.stateStep p k h positive x f) =
      FreeSurfaceModeResolvent.stateStep p k h positive (stateLongitudinal p k x)
        (longitudinalLoadPullback p k f) := by
  change stateLongitudinal p k (stateInclusion p k _) = stateInclusion p k _
  rw [← stateInclusion_longitudinal, resolvent_longitudinal]

theorem history_state_longitudinal (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k))
    (initial : X p k) (m : ℕ) (bound : m ≤ n) :
    stateLongitudinal p k (FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) =
      FreeSurfaceModeEvolutionHistory.state p k h (fun i => longitudinalLoadPullback p k (f i))
        (stateLongitudinal p k initial) m bound := by
  apply FreeSurfaceModeEvolutionHistory.state_recursion_unique p k h
    (fun i => longitudinalLoadPullback p k (f i)) (stateLongitudinal p k initial)
    (fun j b => stateLongitudinal p k (FreeSurfaceModeEvolutionHistory.state p k h f initial j b)) rfl
  intro i
  rw [FreeSurfaceModeEvolutionHistory.state_succ, stateStep_longitudinal]

theorem history_formState_longitudinal (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k))
    (initial : X p k) (i : Fin n) :
    stateFormLongitudinal p k (FreeSurfaceModeEvolutionHistory.formState p k h f initial i) =
      FreeSurfaceModeEvolutionHistory.formState p k h (fun j => longitudinalLoadPullback p k (f j))
        (stateLongitudinal p k initial) i := by
  rw [FreeSurfaceModeEvolutionHistory.formState_resolvent,
    FreeSurfaceModeEvolutionHistory.formState_resolvent, resolvent_longitudinal, history_state_longitudinal]

theorem history_physicalHeight_longitudinal (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k))
    (initial : X p k) (m : ℕ) (bound : m ≤ n) :
    physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) =
      physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h
        (fun i => longitudinalLoadPullback p k (f i)) (stateLongitudinal p k initial) m bound) := by
  rw [← history_state_longitudinal, stateLongitudinal_physicalHeight]

theorem history_physicalHeight_of_longitudinal_eq (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f g : Fin n → StrongDual ℝ (V p k))
    (x y : X p k) (sameInitial : stateLongitudinal p k x = stateLongitudinal p k y)
    (sameLoads : ∀ i, longitudinalLoadPullback p k (f i) = longitudinalLoadPullback p k (g i))
    (m : ℕ) (bound : m ≤ n) :
    physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h f x m bound) =
      physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h g y m bound) := by
  rw [history_physicalHeight_longitudinal p k h f x m bound,
    history_physicalHeight_longitudinal p k h g y m bound, sameInitial]
  exact congrArg (fun loads => physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h loads
    (stateLongitudinal p k y) m bound)) (funext sameLoads)

theorem energyLongitudinal_coordinates (p : Point) (k : Frequency) (u : H p k) (i : Fin 2) :
    (massCoordinates p k).symm (energyLongitudinal p k u i) =
      dataLongitudinal ((massCoordinates p k).symm (u i)) := by
  change (massCoordinates p k).symm (massCoordinates p k _) = _
  exact (massCoordinates p k).symm_apply_apply _

theorem formLongitudinal_coordinates (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    (strainCoordinates p k).symm (formLongitudinal p k v i) =
      dataLongitudinal ((strainCoordinates p k).symm (v i)) := by
  change (strainCoordinates p k).symm (strainCoordinates p k _) = _
  exact (strainCoordinates p k).symm_apply_apply _

theorem energyLongitudinal_norm_split (p : Point) (k : Frequency) (u : H p k) :
    ‖u‖ ^ 2 = ‖energyLongitudinal p k u‖ ^ 2 + ‖u - energyLongitudinal p k u‖ ^ 2 := by
  have orthogonal := energyLongitudinal_orthogonal p k u
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u] at orthogonal
  have square := norm_sub_sq_real u (energyLongitudinal p k u)
  linarith

theorem formLongitudinal_norm_split (p : Point) (k : Frequency) (v : V p k) :
    ‖v‖ ^ 2 = ‖formLongitudinal p k v‖ ^ 2 + ‖v - formLongitudinal p k v‖ ^ 2 := by
  have orthogonal := formLongitudinal_orthogonal p k v
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v] at orthogonal
  have square := norm_sub_sq_real v (formLongitudinal p k v)
  linarith

theorem stateLongitudinal_encodeState (p : Point) (k : Frequency) (u : H p k) (eta : PhaseVector) :
    stateLongitudinal p k (encodeState p k u eta) = encodeState p k (energyLongitudinal p k u) eta := by
  apply state_ext p k <;> rfl

theorem stateFormLongitudinal_encodeForm (p : Point) (k : Frequency) (v : V p k) (eta : PhaseVector) :
    stateFormLongitudinal p k (encodeForm p k v eta) = encodeForm p k (formLongitudinal p k v) eta := by
  apply form_ext p k <;> rfl

theorem energyData_zero (p : Point) (k : Frequency) :
    energyData p k (fun _ => 0) (fun _ => 0) = 0 := by
  have pair : (WithLp.toLp 2 ![0, 0] : Data) = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  apply PiLp.ext
  intro i
  change massCoordinates p k (WithLp.toLp 2 ![0, 0]) = 0
  rw [pair, map_zero]

theorem stateLongitudinal_transverse_energyData (p : Point) (k : Frequency)
    (transverse : Fin 2 → L2) :
    stateLongitudinal p k (encodeState p k (energyData p k (fun _ => 0) transverse) 0) = 0 := by
  rw [stateLongitudinal_encodeState, energyLongitudinal_energyData, energyData_zero]
  apply state_ext p k
  · rfl
  · change heightScale p k • (0 : PhaseVector) = 0
    exact smul_zero _

theorem resolvent_zero (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) :
    FreeSurfaceModeResolvent.resolvent p k h positive 0 0 = 0 := by
  symm
  apply FreeSurfaceModeResolvent.resolvent_unique p k h positive
  simp only [map_zero, smul_zero, zero_add]

theorem stateStep_zero (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) :
    FreeSurfaceModeResolvent.stateStep p k h positive 0 0 = 0 := by
  rw [FreeSurfaceModeResolvent.stateStep, resolvent_zero, map_zero]

theorem history_zero (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (m : ℕ) (bound : m ≤ n) :
    FreeSurfaceModeEvolutionHistory.state p k h (fun _ => 0) 0 m bound = 0 := by
  symm
  apply FreeSurfaceModeEvolutionHistory.state_recursion_unique p k h (fun _ => 0) 0
    (fun _ _ => 0) rfl
  intro i
  exact (stateStep_zero p k (h i).1 (h i).2).symm

theorem resolvent_transverse_invariant (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h)
    (x : X p k) (f : StrongDual ℝ (V p k))
    (transverseInitial : stateLongitudinal p k x = 0)
    (transverseLoad : longitudinalLoadPullback p k f = 0) :
    stateFormLongitudinal p k (FreeSurfaceModeResolvent.resolvent p k h positive x f) = 0 := by
  rw [resolvent_longitudinal, transverseInitial, transverseLoad, resolvent_zero]

theorem history_transverse_invariant (p : Point) (k : Frequency) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p k)) (initial : X p k)
    (transverseInitial : stateLongitudinal p k initial = 0)
    (transverseLoads : ∀ i, longitudinalLoadPullback p k (f i) = 0)
    (m : ℕ) (bound : m ≤ n) :
    stateLongitudinal p k (FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) = 0 ∧
      physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) = 0 := by
  have loads : (fun i => longitudinalLoadPullback p k (f i)) = (fun _ => 0) := funext transverseLoads
  have projected : stateLongitudinal p k (FreeSurfaceModeEvolutionHistory.state p k h f initial m bound) = 0 := by
    rw [history_state_longitudinal, transverseInitial, loads, history_zero]
  refine ⟨projected, ?_⟩
  simpa only [stateLongitudinal_physicalHeight, map_zero] using congrArg (physicalHeight p k) projected

theorem normalVelocityTrace_longitudinal (p : Point) (k : Frequency) (v : V p k) :
    normalVelocityTrace p k (formLongitudinal p k v) = normalVelocityTrace p k v := by
  rw [normalVelocityTrace_inclusion, normalVelocityTrace_inclusion,
    inclusion_longitudinal, normalTrace_longitudinal]

theorem longitudinalPotentialTrace_longitudinal (p : Point) (k : Frequency) (v : V p k) :
    longitudinalPotentialTrace p k (formLongitudinal p k v) = longitudinalPotentialTrace p k v := by
  apply PiLp.ext
  intro i
  rw [longitudinalPotentialTrace_apply, longitudinalPotentialTrace_apply,
    formLongitudinal_coordinates, dataLongitudinal_apply]
  rfl

theorem longitudinalVelocityTrace_longitudinal (p : Point) (k : Frequency) (v : V p k) :
    longitudinalVelocityTrace p k (formLongitudinal p k v) = longitudinalVelocityTrace p k v := by
  rw [longitudinalVelocityTrace_apply, longitudinalVelocityTrace_apply,
    longitudinalPotentialTrace_longitudinal]

theorem transverseVelocityTrace_longitudinal (p : Point) (k : Frequency) (v : V p k) :
    transverseVelocityTrace p k (formLongitudinal p k v) = 0 := by
  apply PiLp.ext
  intro i
  rw [transverseVelocityTrace_apply, formLongitudinal_coordinates, dataLongitudinal_apply]
  change trace (0 : L2) = 0
  exact map_zero _

theorem longitudinalLoadPullback_normalLoad (p : Point) (k : Frequency) (n : PhaseVector) :
    longitudinalLoadPullback p k (normalLoad p k n) = normalLoad p k n := by
  ext v
  rw [longitudinalLoadPullback_apply, normalLoad_apply, normalLoad_apply,
    normalVelocityTrace_longitudinal]

theorem longitudinalLoadPullback_longitudinalLoad (p : Point) (k : Frequency) (l : PhaseVector) :
    longitudinalLoadPullback p k (longitudinalLoad p k l) = longitudinalLoad p k l := by
  ext v
  rw [longitudinalLoadPullback_apply, longitudinalLoad_apply, longitudinalLoad_apply,
    longitudinalVelocityTrace_longitudinal]

theorem longitudinalLoadPullback_transverseLoad (p : Point) (k : Frequency) (t : PhaseVector) :
    longitudinalLoadPullback p k (transverseLoad p k t) = 0 := by
  ext v
  rw [longitudinalLoadPullback_apply, transverseLoad_apply,
    transverseVelocityTrace_longitudinal, inner_zero_right]
  rfl

theorem longitudinalLoadPullback_tractionLoad (p : Point) (k : Frequency) (n l t : PhaseVector) :
    longitudinalLoadPullback p k (tractionLoad p k n l t) = tractionLoad p k n l 0 := by
  simp only [tractionLoad, map_add, longitudinalLoadPullback_normalLoad,
    longitudinalLoadPullback_longitudinalLoad, longitudinalLoadPullback_transverseLoad,
    map_zero, add_zero]

/-- Physical height of the linearized hydrostatic/capillary balance for the nonzero mode. -/
def pressureHeight (p : Point) (k : Frequency) (n : PhaseVector) : PhaseVector :=
  (restoringWeight p k)⁻¹ • n

def pressureState (p : Point) (k : Frequency) (n : PhaseVector) : X p k :=
  encodeState p k 0 (pressureHeight p k n)

def pressureForm (p : Point) (k : Frequency) (n : PhaseVector) : W p k :=
  encodeForm p k 0 (pressureHeight p k n)

theorem pressureState_velocity (p : Point) (k : Frequency) (n : PhaseVector) :
    velocity p k (pressureState p k n) = 0 := rfl

theorem pressureState_physicalHeight (p : Point) (k : Frequency) (n : PhaseVector) :
    physicalHeight p k (pressureState p k n) = pressureHeight p k n :=
  encodeState_physicalHeight p k 0 _

theorem pressureForm_inclusion (p : Point) (k : Frequency) (n : PhaseVector) :
    stateInclusion p k (pressureForm p k n) = pressureState p k n := by
  rw [pressureForm, stateInclusion_encodeForm, map_zero]
  rfl

theorem pressureForm_balance (p : Point) (k : Frequency) (n : PhaseVector) :
    coupledForm p k (pressureForm p k n) = momentumInsert p k (normalLoad p k n) := by
  ext w
  rw [coupledForm_apply, momentumInsert_apply, normalLoad_apply, normalVelocityTrace_inclusion]
  simp only [pressureForm, encodeForm_velocity, encodeForm_heightEnergy, pressureHeight,
    energyNormalTrace_apply, map_zero, inner_zero_left, zero_add, sub_zero]
  rw [smul_smul, real_inner_smul_left, inner_smul_right]
  calc
    _ = (heightScale p k ^ 2 * (restoringWeight p k)⁻¹) *
        inner ℝ n (normalTrace p k (inclusion p k (formVelocity p k w))) := by ring
    _ = _ := by rw [heightScale_sq, mul_inv_cancel₀ (restoringWeight_pos p k).ne', one_mul]

theorem pressure_resolvent (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) (n : PhaseVector) :
    FreeSurfaceModeResolvent.resolvent p k h positive (pressureState p k n) (normalLoad p k n) =
      pressureForm p k n := by
  symm
  apply FreeSurfaceModeResolvent.resolvent_unique p k h positive
  rw [pressureForm_inclusion, pressureForm_balance]

theorem pressure_stateStep (p : Point) (k : Frequency) (h : ℝ) (positive : 0 < h) (n : PhaseVector) :
    FreeSurfaceModeResolvent.stateStep p k h positive (pressureState p k n) (normalLoad p k n) =
      pressureState p k n := by
  rw [FreeSurfaceModeResolvent.stateStep, pressure_resolvent, pressureForm_inclusion]

theorem pressure_history_state (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n : PhaseVector) (m : ℕ) (bound : m ≤ steps) :
    FreeSurfaceModeEvolutionHistory.state p k h (fun _ => normalLoad p k n) (pressureState p k n) m bound =
      pressureState p k n := by
  symm
  apply FreeSurfaceModeEvolutionHistory.state_recursion_unique p k h (fun _ => normalLoad p k n)
    (pressureState p k n) (fun _ _ => pressureState p k n) rfl
  intro i
  exact (pressure_stateStep p k (h i).1 (h i).2 n).symm

theorem pressure_history_formState (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n : PhaseVector) (i : Fin steps) :
    FreeSurfaceModeEvolutionHistory.formState p k h (fun _ => normalLoad p k n) (pressureState p k n) i =
      pressureForm p k n := by
  rw [FreeSurfaceModeEvolutionHistory.formState_resolvent, pressure_history_state, pressure_resolvent]

theorem pressure_history_physicalHeight (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n : PhaseVector) (m : ℕ) (bound : m ≤ steps) :
    physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h (fun _ => normalLoad p k n)
      (pressureState p k n) m bound) = (restoringWeight p k)⁻¹ • n := by
  rw [pressure_history_state, pressureState_physicalHeight]
  rfl

def tractionHistoryLoad (p : Point) (k : Frequency) {steps : ℕ}
    (n l t : Fin steps → PhaseVector) : Fin steps → StrongDual ℝ (V p k) :=
  fun i => tractionLoad p k (n i) (l i) (t i)

/-- No initial form lift is required: both transverse profiles range over the entire kinetic L2 space. -/
theorem history_physicalHeight_transverse_independent (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t s : Fin steps → PhaseVector)
    (d transverse₀ transverse₁ : Fin 2 → L2) (eta : PhaseVector) (m : ℕ) (bound : m ≤ steps) :
    physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h (tractionHistoryLoad p k n l t)
      (encodeState p k (energyData p k d transverse₀) eta) m bound) =
      physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h (tractionHistoryLoad p k n l s)
        (encodeState p k (energyData p k d transverse₁) eta) m bound) := by
  apply history_physicalHeight_of_longitudinal_eq
  · rw [stateLongitudinal_encodeState, stateLongitudinal_encodeState,
      energyLongitudinal_energyData, energyLongitudinal_energyData]
  · intro i
    exact (longitudinalLoadPullback_tractionLoad p k (n i) (l i) (t i)).trans
      (longitudinalLoadPullback_tractionLoad p k (n i) (l i) (s i)).symm

theorem transverse_traction_history (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (t : Fin steps → PhaseVector)
    (transverse : Fin 2 → L2) (m : ℕ) (bound : m ≤ steps) :
    stateLongitudinal p k (FreeSurfaceModeEvolutionHistory.state p k h
      (tractionHistoryLoad p k (fun _ => 0) (fun _ => 0) t)
      (encodeState p k (energyData p k (fun _ => 0) transverse) 0) m bound) = 0 ∧
      physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h
        (tractionHistoryLoad p k (fun _ => 0) (fun _ => 0) t)
        (encodeState p k (energyData p k (fun _ => 0) transverse) 0) m bound) = 0 := by
  apply history_transverse_invariant
  · exact stateLongitudinal_transverse_energyData p k transverse
  · intro i
    simpa only [tractionHistoryLoad, tractionLoad, map_zero, zero_add, add_zero] using
      longitudinalLoadPullback_transverseLoad p k (t i)

theorem pressure_height_with_transverse_history (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n : PhaseVector) (t : Fin steps → PhaseVector)
    (transverse : Fin 2 → L2) (m : ℕ) (bound : m ≤ steps) :
    physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h
      (tractionHistoryLoad p k (fun _ => n) (fun _ => 0) t)
      (encodeState p k (energyData p k (fun _ => 0) transverse) (pressureHeight p k n)) m bound) =
        pressureHeight p k n := by
  calc
    _ = physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h
        (tractionHistoryLoad p k (fun _ => n) (fun _ => 0) (fun _ => 0))
        (encodeState p k (energyData p k (fun _ => 0) (fun _ => 0)) (pressureHeight p k n)) m bound) :=
      history_physicalHeight_transverse_independent p k h (fun _ => n) (fun _ => 0) t (fun _ => 0)
        (fun _ => 0) transverse (fun _ => 0) (pressureHeight p k n) m bound
    _ = _ := by
      have loads : tractionHistoryLoad p k (fun _ : Fin steps => n) (fun _ => 0) (fun _ => 0) =
          (fun _ => normalLoad p k n) := by
        funext i
        simp only [tractionHistoryLoad, tractionLoad, map_zero, add_zero]
      rw [loads, energyData_zero]
      exact pressure_history_physicalHeight p k h n m bound

theorem traction_history_work (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (initial : X p k) (m : ℕ) (bound : m ≤ steps) :
    FreeSurfaceModeEvolutionHistory.work p k h (tractionHistoryLoad p k n l t) initial m bound =
      ∑ i : Fin m, (h (i.castLE bound)).1 *
        (let v := formVelocity p k (FreeSurfaceModeEvolutionHistory.formState p k h
            (tractionHistoryLoad p k n l t) initial (i.castLE bound));
          inner ℝ (n (i.castLE bound)) (normalVelocityTrace p k v) +
            inner ℝ (l (i.castLE bound)) (longitudinalVelocityTrace p k v) +
            inner ℝ (t (i.castLE bound)) (transverseVelocityTrace p k v)) := by
  change (∑ i : Fin m, (h (i.castLE bound)).1 *
    tractionLoad p k (n (i.castLE bound)) (l (i.castLE bound)) (t (i.castLE bound))
      (formVelocity p k (FreeSurfaceModeEvolutionHistory.formState p k h
        (tractionHistoryLoad p k n l t) initial (i.castLE bound)))) = _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun r : ℝ => (h (i.castLE bound)).1 * r)
    (tractionLoad_apply p k (n (i.castLE bound)) (l (i.castLE bound)) (t (i.castLE bound)) _)

theorem traction_history_physical_energy_identity (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (initial : X p k) (m : ℕ) (bound : m ≤ steps) :
    stateNormSq p k
        (velocity p k (FreeSurfaceModeEvolutionHistory.state p k h (tractionHistoryLoad p k n l t) initial m bound))
        (physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h (tractionHistoryLoad p k n l t) initial m bound)) -
      stateNormSq p k (velocity p k initial) (physicalHeight p k initial) +
      FreeSurfaceModeEvolutionHistory.incrementEnergy p k h (tractionHistoryLoad p k n l t) initial m bound +
      2 * FreeSurfaceModeEvolutionHistory.velocityEnergy p k h (tractionHistoryLoad p k n l t) initial m bound =
        2 * ∑ i : Fin m, (h (i.castLE bound)).1 *
          (let v := formVelocity p k (FreeSurfaceModeEvolutionHistory.formState p k h
              (tractionHistoryLoad p k n l t) initial (i.castLE bound));
            inner ℝ (n (i.castLE bound)) (normalVelocityTrace p k v) +
              inner ℝ (l (i.castLE bound)) (longitudinalVelocityTrace p k v) +
              inner ℝ (t (i.castLE bound)) (transverseVelocityTrace p k v)) := by
  have identity := FreeSurfaceModeEvolutionHistory.physical_energy_identity p k h
    (tractionHistoryLoad p k n l t) initial m bound
  rw [traction_history_work] at identity
  exact identity

theorem traction_history_loadEnergy_bound (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (m : ℕ) (bound : m ≤ steps) :
    FreeSurfaceModeEvolutionHistory.loadEnergy p k h (tractionHistoryLoad p k n l t) m bound ≤
      ∑ i : Fin m, (h (i.castLE bound)).1 *
        ((‖n (i.castLE bound)‖ ^ 2 + ‖l (i.castLE bound)‖ ^ 2) /
          (2 * p.1.viscosity * waveNumber k) +
          ‖t (i.castLE bound)‖ ^ 2 / (p.1.viscosity * waveNumber k)) := by
  change (∑ i : Fin m, (h (i.castLE bound)).1 *
    ‖tractionLoad p k (n (i.castLE bound)) (l (i.castLE bound)) (t (i.castLE bound))‖ ^ 2) ≤ _
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (tractionLoad_norm_sq_le p k (n (i.castLE bound)) (l (i.castLE bound)) (t (i.castLE bound)))
    (h (i.castLE bound)).2.le

theorem traction_history_energy_increment_bound (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (initial : X p k) (m : ℕ) (bound : m ≤ steps) :
    stateNormSq p k
        (velocity p k (FreeSurfaceModeEvolutionHistory.state p k h (tractionHistoryLoad p k n l t) initial m bound))
        (physicalHeight p k (FreeSurfaceModeEvolutionHistory.state p k h (tractionHistoryLoad p k n l t) initial m bound)) +
      FreeSurfaceModeEvolutionHistory.incrementEnergy p k h (tractionHistoryLoad p k n l t) initial m bound ≤
      stateNormSq p k (velocity p k initial) (physicalHeight p k initial) +
        (∑ i : Fin m, (h (i.castLE bound)).1 *
          ((‖n (i.castLE bound)‖ ^ 2 + ‖l (i.castLE bound)‖ ^ 2) /
            (2 * p.1.viscosity * waveNumber k) +
            ‖t (i.castLE bound)‖ ^ 2 / (p.1.viscosity * waveNumber k))) / 2 := by
  have budget := FreeSurfaceModeEvolutionHistory.energy_increment_bound p k h
    (tractionHistoryLoad p k n l t) initial m bound
  have forcing := traction_history_loadEnergy_bound p k h n l t m bound
  simp only [stateNormSq, ← physical_state_norm_sq]
  linarith

theorem traction_history_dualDerivative_balance (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (initial : X p k) (i : Fin steps) (w : W p k) :
    FreeSurfaceModeEvolutionHistory.dualDerivative p k h (tractionHistoryLoad p k n l t) initial i w =
      inner ℝ (n i) (normalVelocityTrace p k (formVelocity p k w)) +
        inner ℝ (l i) (longitudinalVelocityTrace p k (formVelocity p k w)) +
        inner ℝ (t i) (transverseVelocityTrace p k (formVelocity p k w)) -
        coupledForm p k (FreeSurfaceModeEvolutionHistory.formState p k h
          (tractionHistoryLoad p k n l t) initial i) w := by
  simp only [FreeSurfaceModeEvolutionHistory.dualDerivative_balance, sub_apply,
    momentumInsert_apply, tractionHistoryLoad, tractionLoad_apply]

/-- This is the global step-function balance, including grid knots, not a derivative assertion there. -/
theorem traction_history_step_balance (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (initial : X p k) (a time : ℝ) :
    FreeSurfaceModeEvolutionHistory.stepDual p k h (tractionHistoryLoad p k n l t) initial a time =
      momentumInsert p k (FreeSurfaceModeEvolutionHistory.stepLoad p k h (tractionHistoryLoad p k n l t) a time) -
        coupledForm p k (FreeSurfaceModeEvolutionHistory.rightForm p k h
          (tractionHistoryLoad p k n l t) initial a time) := by
  simpa only [FreeSurfaceModeWeakEnergy.evolutionRhs] using
    FreeSurfaceModeEvolutionHistory.step_balance p k h (tractionHistoryLoad p k n l t) initial a time

theorem traction_history_boundary_formula (p : Point) (k : Frequency) {steps : ℕ}
    (h : Fin steps → {r : ℝ // 0 < r}) (n l t : Fin steps → PhaseVector)
    (initial : X p k) (a : ℝ) (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ time, deriv θ time • FreeSurfaceModeWeakEnergy.formPivot p k
        (FreeSurfaceModeEvolutionHistory.rightForm p k h (tractionHistoryLoad p k n l t) initial a time)
        ∂timeMeasure a (finish h a)) +
      (∫ time, θ time • FreeSurfaceModeEvolutionHistory.stepDual p k h
        (tractionHistoryLoad p k n l t) initial a time ∂timeMeasure a (finish h a)) =
      θ (finish h a) • pivot p k (FreeSurfaceModeEvolutionHistory.state p k h
        (tractionHistoryLoad p k n l t) initial steps le_rfl) - θ a • pivot p k initial -
        (∫ time, deriv θ time • FreeSurfaceModeEvolutionHistory.defect p k h
          (tractionHistoryLoad p k n l t) initial a time ∂timeMeasure a (finish h a)) :=
  FreeSurfaceModeEvolutionHistory.boundary_formula p k h (tractionHistoryLoad p k n l t) initial a θ smooth

end
end Navier.Semantics.FreeSurfaceModeTractionEvolution
