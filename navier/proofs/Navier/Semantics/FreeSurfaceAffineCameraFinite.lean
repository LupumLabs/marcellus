import Navier.Semantics.FreeSurfaceAffineCameraMeasure
import Navier.Semantics.FreeSurfaceWeightedObservationMeasure

/-! Finite atomic affine cameras, retaining their original tagged source mass. -/

namespace Navier.Semantics.FreeSurfaceAffineCameraFinite

open Set Filter MeasureTheory FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier
open FreeSurfaceAffineCameraMeasure FreeSurfaceCamera FreeSurfaceWeightedObservationMeasure
open scoped ENNReal NNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Source (n : ℕ) := Fin n × Horizontal

def branchSource {n : ℕ} (j : Fin n) : Measure (Source n) :=
  (Measure.dirac j).prod unitMeasure

instance branchSource_probability {n : ℕ} (j : Fin n) :
    IsProbabilityMeasure (branchSource j) := by
  unfold branchSource
  infer_instance

def sourceMeasure {n : ℕ} (weights : Fin n → ℝ≥0) : Measure (Source n) :=
  Measure.sum (fun j => (weights j : ℝ≥0∞) • branchSource j)

instance sourceMeasure_finite {n : ℕ} (weights : Fin n → ℝ≥0) :
    IsFiniteMeasure (sourceMeasure weights) := by
  haveI (j : Fin n) : IsFiniteMeasure ((weights j : ℝ≥0∞) • branchSource j) :=
    (branchSource j).smul_finite ENNReal.coe_ne_top
  unfold sourceMeasure
  infer_instance

def time {n : ℕ} (times : Fin n → ℝ) (z : Source n) : ℝ := times z.1

def hit {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (z : Source n) : Horizontal := FreeSurfaceAffineCameraMeasure.hit (A z.1) (offset z.1) z.2

theorem time_measurable {n : ℕ} (times : Fin n → ℝ) : Measurable (time times) :=
  (measurable_of_countable times).comp measurable_fst

theorem hit_measurable {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal) :
    Measurable (hit A offset) := by
  apply Continuous.measurable
  exact continuous_prod_of_discrete_left.mpr (fun j => hit_continuous (A j) (offset j))

theorem sourceMeasure_univ {n : ℕ} (weights : Fin n → ℝ≥0) :
    sourceMeasure weights univ = ∑ j, (weights j : ℝ≥0∞) := by
  simp [sourceMeasure]

theorem sourceMeasure_real_univ {n : ℕ} (weights : Fin n → ℝ≥0) :
    (sourceMeasure weights).real univ = ∑ j, (weights j : ℝ) := by
  rw [Measure.real, sourceMeasure_univ, ENNReal.toReal_sum]
  · simp
  · intro j _
    exact ENNReal.coe_ne_top

theorem sourceMeasure_mono {n : ℕ} {retained weights : Fin n → ℝ≥0}
    (le_weights : ∀ j, retained j ≤ weights j) :
    sourceMeasure retained ≤ sourceMeasure weights := by
  rw [sourceMeasure, sourceMeasure, Measure.sum_fintype, Measure.sum_fintype]
  apply Finset.sum_le_sum
  intro j _
  apply Measure.le_iff.mpr
  intro s _
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_weights j)) _

theorem zero_weight_branch {n : ℕ} (j : Fin n) :
    (0 : ℝ≥0∞) • branchSource j = 0 := zero_smul _ _

theorem timeMarginal_eq {n : ℕ} (weights : Fin n → ℝ≥0) (times : Fin n → ℝ) :
    Measure.map (time times) (sourceMeasure weights) =
      Measure.sum (fun j => (weights j : ℝ≥0∞) • Measure.dirac (times j)) := by
  rw [sourceMeasure, Measure.map_sum (time_measurable times).aemeasurable]
  congr 1
  funext j
  rw [Measure.map_smul, branchSource, Measure.dirac_prod,
    Measure.map_map (time_measurable times) measurable_prodMk_left]
  change (weights j : ℝ≥0∞) • Measure.map (fun _ : Horizontal => times j) unitMeasure = _
  rw [Measure.map_const, measure_univ, one_smul]

theorem joint_eq {n : ℕ} (weights : Fin n → ℝ≥0) (times : Fin n → ℝ)
    (A : Fin n → Matrix2) (offset : Fin n → Horizontal) :
    Measure.map (fun z => (time times z, hit A offset z)) (sourceMeasure weights) =
      Measure.sum (fun j => (weights j : ℝ≥0∞) •
        (Measure.dirac (times j)).prod (hitMeasure (A j) (offset j))) := by
  have measurableJoint := (time_measurable times).prodMk (hit_measurable A offset)
  rw [sourceMeasure, Measure.map_sum measurableJoint.aemeasurable]
  congr 1
  funext j
  rw [Measure.map_smul, branchSource, Measure.dirac_prod,
    Measure.map_map measurableJoint measurable_prodMk_left, Measure.dirac_prod,
    hitMeasure, Measure.map_map measurable_prodMk_left (hit_continuous (A j) (offset j)).measurable]
  rfl

structure Admissible {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ) : Prop where
  positive : 0 < ∑ j, (weights j : ℝ)
  time_inside : ∀ j, weights j ≠ 0 → times j ∈ Icc first last
  determinant : ∀ j, weights j ≠ 0 → Matrix.det (A j) ≠ 0
  image_inside : ∀ j, weights j ≠ 0 → MapsTo (affine (A j) (offset j)) unitPatch unitPatch
  inverse_bound : ∀ j, weights j ≠ 0 → |Matrix.det (A j)|⁻¹ ≤ (B : ℝ)

theorem time_inside {n : ℕ} {A : Fin n → Matrix2} {offset : Fin n → Horizontal}
    {times : Fin n → ℝ} {weights : Fin n → ℝ≥0} {B : ℝ≥0} {first last : ℝ}
    (h : Admissible A offset times weights B first last) :
    ∀ᵐ z ∂sourceMeasure weights, time times z ∈ Icc first last := by
  apply Measure.ae_sum_iff.mpr
  intro j
  by_cases zero : weights j = 0
  · simp [zero]
  · apply Measure.ae_smul_measure
    rw [branchSource, Measure.dirac_prod]
    apply (ae_map_iff measurable_prodMk_left.aemeasurable
      ((time_measurable times) measurableSet_Icc)).mpr
    exact Eventually.of_forall (fun _ => h.time_inside j zero)

theorem joint_le {n : ℕ} {A : Fin n → Matrix2} {offset : Fin n → Horizontal}
    {times : Fin n → ℝ} {weights : Fin n → ℝ≥0} {B : ℝ≥0} {first last : ℝ}
    (h : Admissible A offset times weights B first last) :
    Measure.map (fun z => (time times z, hit A offset z)) (sourceMeasure weights) ≤
      ((Measure.map (time times) (sourceMeasure weights)).withDensity
        (fun _ => (B : ℝ≥0∞))).prod area := by
  rw [joint_eq, timeMarginal_eq, withDensity_const, Measure.prod_smul_left,
    Measure.prod_sum_left, Measure.sum_fintype, Measure.sum_fintype, Finset.smul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases zero : weights j = 0
  · simp [zero]
  · have bound := hitMeasure_le (A j) (offset j) B (h.determinant j zero)
      (h.image_inside j zero) (h.inverse_bound j zero)
    have tagged :
        Measure.map (Prod.mk (times j)) (hitMeasure (A j) (offset j)) ≤
          Measure.map (Prod.mk (times j)) ((B : ℝ≥0∞) • area) :=
      Measure.map_mono bound measurable_prodMk_left
    rw [Measure.map_smul, ← Measure.dirac_prod, ← Measure.dirac_prod] at tagged
    rw [Measure.prod_smul_left, smul_smul, mul_comm (B : ℝ≥0∞), ← smul_smul]
    apply Measure.le_iff.mpr
    intro s _
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (tagged s) _

def camera {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last) : Camera (Source n) first last where
  original := sourceMeasure weights
  finite := sourceMeasure_finite weights
  positive := by rw [sourceMeasure_real_univ]; exact h.positive
  time := time times
  hit := hit A offset
  time_measurable := time_measurable times
  hit_measurable := hit_measurable A offset
  time_inside := time_inside h
  beta := fun _ => B
  beta_measurable := measurable_const
  beta_integrable := integrable_const _
  density := joint_le h

theorem camera_original {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last) :
    (camera A offset times weights B first last h).original = sourceMeasure weights := rfl

theorem camera_mass {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last) :
    (camera A offset times weights B first last h).mass = ∑ j, (weights j : ℝ) :=
  sourceMeasure_real_univ weights

theorem camera_timeMarginal {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last) :
    (camera A offset times weights B first last h).timeMarginal =
      Measure.sum (fun j => (weights j : ℝ≥0∞) • Measure.dirac (times j)) :=
  timeMarginal_eq weights times

def coverage {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights retained : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last)
    (le_weights : ∀ j, retained j ≤ weights j) :
    Coverage (camera A offset times weights B first last h) where
  retained := sourceMeasure retained
  le_original := sourceMeasure_mono le_weights

theorem coverage_fraction {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights retained : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last)
    (le_weights : ∀ j, retained j ≤ weights j) :
    (coverage A offset times weights retained B first last h le_weights).fraction =
      (∑ j, (retained j : ℝ)) / ∑ j, (weights j : ℝ) := by
  rw [Coverage.fraction, camera_mass]
  exact congrArg (fun r : ℝ => r / ∑ j, (weights j : ℝ)) (sourceMeasure_real_univ retained)

theorem observation_identities {n : ℕ} (A : Fin n → Matrix2) (offset : Fin n → Horizontal)
    (times : Fin n → ℝ) (weights retained : Fin n → ℝ≥0) (B : ℝ≥0) (first last : ℝ)
    (h : Admissible A offset times weights B first last)
    (le_weights : ∀ j, retained j ≤ weights j) :
    let c := camera A offset times weights B first last h
    let v := coverage A offset times weights retained B first last h le_weights
    let o := Observation.ofCamera c v
    o.original = sourceMeasure weights ∧ o.retained = sourceMeasure retained ∧
      o.time = time times ∧ o.hit = hit A offset ∧
      o.mass = ∑ j, (weights j : ℝ) ∧
      o.fraction = (∑ j, (retained j : ℝ)) / ∑ j, (weights j : ℝ) := by
  refine ⟨rfl, rfl, rfl, rfl, camera_mass A offset times weights B first last h, ?_⟩
  exact coverage_fraction A offset times weights retained B first last h le_weights

end
end Navier.Semantics.FreeSurfaceAffineCameraFinite
