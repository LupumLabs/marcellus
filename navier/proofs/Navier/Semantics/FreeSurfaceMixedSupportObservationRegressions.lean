import Navier.Semantics.FreeSurfaceMixedSupportObservation
import Navier.Semantics.FreeSurfaceCameraRegressions

/-! Temporal atoms, unresolved spatial atoms and the unchanged original mass. -/

namespace Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceGlobalStateSpace
open FreeSurfaceGlobalEvolution FreeSurfaceCamera FreeSurfaceCameraRegressions
open FreeSurfaceWeightedObservationMeasure FreeSurfaceVisibilityCoverage FreeSurfaceMixedSupportObservation
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

variable {a b : ℝ}

theorem oneTime_mass (t : ℝ) (inside : t ∈ Icc a b) : (oneTime t inside).mass = 1 := by
  simpa only [oneTime, measureReal_def, Measure.dirac_apply_of_mem (mem_univ t),
    ENNReal.toReal_one] using productCamera_mass (Measure.dirac t) (by simp) (by simpa using inside)

def atom (t : ℝ) : Measure (ℝ × Horizontal) := Measure.dirac (t, 0)

instance atom_finite (t : ℝ) : IsFiniteMeasure (atom t) := by
  unfold atom
  infer_instance

/-- One diffuse shutter plus two unresolved units at one spatial point. -/
def mixed (t : ℝ) (inside : t ∈ Icc a b) : Observation (ℝ × Horizontal) a b where
  original := (oneTime t inside).original + (atom t + atom t)
  finite := inferInstance
  positive := by
    rw [measureReal_add_apply]
    change 0 < (oneTime t inside).mass + _
    rw [oneTime_mass]
    positivity
  retained := (oneTime t inside).original
  le_original := by
    intro s
    simp only [Measure.add_apply]
    exact le_add_right le_rfl
  time := Prod.fst
  hit := Prod.snd
  time_measurable := measurable_fst
  hit_measurable := measurable_snd
  time_inside := by
    rw [ae_add_measure_iff]
    refine ⟨(oneTime t inside).time_inside, ?_⟩
    rw [ae_add_measure_iff]
    constructor <;> simpa [atom] using inside

def mixedCamera (t : ℝ) (inside : t ∈ Icc a b) : RetainedCamera (mixed t inside) where
  camera := oneTime t inside
  original_eq := rfl
  time_eq := rfl
  hit_eq := rfl

theorem mixed_original_mass (t : ℝ) (inside : t ∈ Icc a b) : (mixed t inside).mass = 3 := by
  change ((oneTime t inside).original + (atom t + atom t)).real univ = 3
  rw [measureReal_add_apply, measureReal_add_apply]
  change (oneTime t inside).mass + _ = _
  rw [oneTime_mass]
  norm_num [measureReal_def, atom]

theorem mixed_retained_mass (t : ℝ) (inside : t ∈ Icc a b) :
    (mixed t inside).retained.real univ = 1 := oneTime_mass t inside

theorem mixed_omitted_mass (t : ℝ) (inside : t ∈ Icc a b) :
    (mixed t inside).omitted.real univ = 2 := by
  rw [Observation.omitted_mass, mixed_original_mass, mixed_retained_mass]
  norm_num

theorem mixed_has_spatial_atom (t : ℝ) (inside : t ∈ Icc a b) :
    0 < (mixed t inside).original {z | (mixed t inside).hit z = 0} := by
  change 0 < ((oneTime t inside).original + (atom t + atom t)) {z | z.2 = 0}
  simp only [Measure.add_apply]
  have atomic : atom t {z | z.2 = 0} = 1 := by simp [atom]
  rw [atomic]
  positivity

theorem mixed_original_camera_rejected (t : ℝ) (inside : t ∈ Icc a b) :
    ¬∃ c : Camera (ℝ × Horizontal) a b,
      c.original = (mixed t inside).original ∧ c.hit = (mixed t inside).hit :=
  spatial_point_sampling_rejected _ _ 0 (mixed_has_spatial_atom t inside)

/-- The diffuse contribution vanishes; both unresolved original units remain. -/
def atomResponse : ℝ × Horizontal → ℝ := by
  classical
  exact fun z => if z.2 = 0 then 1 else 0

theorem mixed_atom_exact (t : ℝ) (inside : t ∈ Icc a b) :
    output (mixed t inside) atomResponse = 2 / 3 := by
  have away : atomResponse =ᵐ[(oneTime t inside).original] fun _ => 0 := by
    have null := spatial_atom_zero (oneTime t inside) 0
    change (oneTime t inside).original {z | z.2 = 0} = 0 at null
    have avoid : ∀ᵐ z ∂(oneTime t inside).original, z.2 ≠ 0 := by
      simpa only [ae_iff, not_not] using null
    exact avoid.mono (fun z hz => by simp [atomResponse, hz])
  have diffuseIntegrable : Integrable atomResponse (oneTime t inside).original :=
    (integrable_const (0 : ℝ)).congr away.symm
  have atomIntegrable : Integrable atomResponse (atom t) := by
    unfold atom
    exact integrable_dirac (by finiteness)
  unfold output
  rw [mixed_original_mass]
  change (∫ z, atomResponse z ∂((oneTime t inside).original + (atom t + atom t))) / 3 = _
  rw [integral_add_measure diffuseIntegrable (atomIntegrable.add_measure atomIntegrable),
    integral_add_measure atomIntegrable atomIntegrable, integral_congr_ae away, integral_zero]
  norm_num [atom, atomResponse]

variable {p : Point} (ordered : a < b)
  {f g : FreeSurfaceGlobalTraction.Input p a b} {x y : State p}
  (u : Solution f x) (v : Solution g y)

theorem atomic_time_energy (t : ℝ) (inside : t ∈ Icc a b) :
    RetainedCamera.energyAverage (mixedCamera t inside) u v =
      ‖u.trace t - v.trace t‖ ^ 2 / p.1.surfaceTension := by
  have marginal : (oneTime t inside).timeMarginal = Measure.dirac t :=
    productCamera_marginal _ _ _
  have beta : (oneTime t inside).beta = fun _ => 1 := rfl
  change (1 / ((oneTime t inside).mass * p.1.surfaceTension)) *
    (∫ s, ((oneTime t inside).beta s : ℝ) * ‖u.trace s - v.trace s‖ ^ 2
      ∂(oneTime t inside).timeMarginal) = _
  rw [oneTime_mass, marginal, beta]
  simp only [NNReal.coe_one, one_mul, integral_dirac]
  ring

/-- A temporal atom uses the actual continuous energy state at that time. -/
theorem temporal_atom_response (t : ℝ) (inside : t ∈ Icc a b)
    {first second : ℝ × Horizontal → ℝ}
    (firstIntegrable : Integrable first (mixed t inside).original)
    (secondIntegrable : Integrable second (mixed t inside).original)
    {gain oscillation : ℝ} (gainNonnegative : 0 ≤ gain) (oscillationNonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂(mixed t inside).original, |second z - first z| ≤ oscillation)
    (response : ∀ᵐ z ∂(mixed t inside).retained,
      |second z - first z| ≤ gain *
        ‖RetainedCamera.slopeError (mixedCamera t inside) ordered u v z‖) :
    |output (mixed t inside) second - output (mixed t inside) first| ≤
      (gain * Real.sqrt (‖u.trace t - v.trace t‖ ^ 2 / p.1.surfaceTension) + 2 * oscillation) / 3 := by
  have bound := RetainedCamera.response_bound (mixedCamera t inside) ordered u v
    firstIntegrable secondIntegrable gainNonnegative oscillationNonnegative range response
  rw [mixed_original_mass, mixed_omitted_mass, atomic_time_energy] at bound
  change _ ≤ (gain * ((oneTime t inside).mass * _) + _) / 3 at bound
  simpa only [oneTime_mass, one_mul, mul_comm oscillation 2] using bound

theorem startup_uses_initial_state :
    RetainedCamera.energyAverage (mixedCamera a ⟨le_rfl, ordered.le⟩) u v =
      ‖x - y‖ ^ 2 / p.1.surfaceTension := by
  rw [atomic_time_energy, u.initial_eq, v.initial_eq]

/-- Ordinary load arrivals in the admitted L2 class consume this same state;
the theorem makes no assertion about a classical incoming stress trace. -/
theorem ordinary_arrival_continuous (event : ℝ) (inside : event ∈ Ioo a b) :
    ContinuousWithinAt u.trace (Icc a b) event ∧
      ContinuousWithinAt v.trace (Icc a b) event ∧
      RetainedCamera.energyAverage (mixedCamera event ⟨inside.1.le, inside.2.le⟩) u v =
        ‖u.trace event - v.trace event‖ ^ 2 / p.1.surfaceTension :=
  ⟨u.continuous event ⟨inside.1.le, inside.2.le⟩,
    v.continuous event ⟨inside.1.le, inside.2.le⟩, atomic_time_energy u v event _⟩

theorem zero_retention (t : ℝ) (inside : t ∈ Icc a b) {first second : ℝ × Horizontal → ℝ}
    (firstIntegrable : Integrable first (mixed t inside).original)
    (secondIntegrable : Integrable second (mixed t inside).original)
    {oscillation : ℝ} (nonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂(mixed t inside).original, |second z - first z| ≤ oscillation) :
    |output (mixed t inside).empty second - output (mixed t inside).empty first| ≤ oscillation := by
  have bound := zero_retention_bound (mixed t inside).empty rfl firstIntegrable secondIntegrable
    nonnegative range
  have omitted : (mixed t inside).empty.omitted.real univ = (mixed t inside).mass := by
    simp only [Observation.omitted, Observation.empty, Measure.sub_zero, Observation.mass]
  rw [omitted] at bound
  change _ ≤ (0 + oscillation * (mixed t inside).mass) / (mixed t inside).mass at bound
  simpa only [zero_add, mul_div_cancel_right₀ _ (mixed t inside).mass_pos.ne'] using bound

theorem zero_retention_has_no_camera (t : ℝ) (inside : t ∈ Icc a b) :
    IsEmpty (RetainedCamera (mixed t inside).empty) := RetainedCamera.no_camera_of_zero rfl

theorem null_set_changes (t : ℝ) (inside : t ∈ Icc a b)
    (N : Set Horizontal) (null : area N = 0) {F G : ℝ × Horizontal → SlopeVector}
    (same : ∀ s z, z ∉ N → F (s, z) = G (s, z)) :
    (∫ z, ‖F ((mixed t inside).time z, (mixed t inside).hit z)‖ ∂(mixed t inside).retained) =
      ∫ z, ‖G ((mixed t inside).time z, (mixed t inside).hit z)‖ ∂(mixed t inside).retained := by
  exact integral_congr_ae ((retained_null_spatial_changes (mixedCamera t inside) N null same).mono
    (fun _ equal => congrArg norm equal))

end
end Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions
