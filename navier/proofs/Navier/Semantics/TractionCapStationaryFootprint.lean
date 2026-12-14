import Navier.Semantics.TractionCapStationaryMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-! The centered physical unit disk on the stationary family's probability area.

`Point` has the product topology and its default norm is not used to define the
disk. Euclidean disk volume is transported through `WithLp.toLp 2`. Strict cell
containment is proved before restriction to the same centered normalized area
used by the complete boundary cap. The height-energy coercivity estimate is
an explicit premise, not a conclusion about any physical PDE trajectory.
-/

namespace Navier.Semantics.TractionCapStationaryFootprint

open Set MeasureTheory TractionCapStationaryMoments
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev DiskSpace := EuclideanSpace ℝ (Fin 2)

def centeredCell : Set Point := Set.univ.pi (fun _ => Ioc (-Real.pi) Real.pi)

/-- A Euclidean unit disk, not the sup-norm ball on finite-function points. -/
def disk : Set Point := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

def kernel : Point → ℝ := disk.indicator (fun _ => 4 * Real.pi)

def observation (q : Point → ℝ) : ℝ := ∫ x, kernel x * q x ∂area

def observationNormSquared : ℝ := 3141593 / 250000

theorem centeredCell_measurable : MeasurableSet centeredCell :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem disk_isClosed : IsClosed disk := by
  exact isClosed_le (by fun_prop) continuous_const

theorem disk_measurable : MeasurableSet disk := disk_isClosed.measurableSet

theorem disk_eq_euclidean_preimage :
    disk = (WithLp.toLp 2 : Point → DiskSpace) ⁻¹' Metric.closedBall 0 1 := by
  ext x
  simp only [disk, mem_setOf_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have norm_square : ‖(WithLp.toLp 2 x : DiskSpace)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [← norm_square]
  simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg (WithLp.toLp 2 x : DiskSpace))
    (by norm_num : (0 : ℝ) ≤ 1))

/-- The physical disk lies strictly inside both centered coordinate seams. -/
theorem disk_subset_centeredCell : disk ⊆ centeredCell := by
  intro x hx
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_d6]
  intro i _hi
  have hsq : x i ^ 2 ≤ 1 := by
    fin_cases i
    · change x 0 ^ 2 ≤ 1
      nlinarith [sq_nonneg (x 1)]
    · change x 1 ^ 2 ≤ 1
      nlinarith [sq_nonneg (x 0)]
  constructor <;> nlinarith

/-- Lebesgue product coordinates and the Euclidean disk have the same volume.
This uses a proved measure-preserving coordinate equivalence. -/
theorem disk_volume : volume disk = ENNReal.ofReal Real.pi := by
  rw [disk_eq_euclidean_preimage,
    (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
  simp

/-- The original product probability measure equals normalized physical area
restricted to the full centered fundamental cell. -/
theorem area_eq_normalized_restrict :
    area = ((ENNReal.ofReal period)⁻¹) ^ 2 • (volume : Measure Point).restrict centeredCell := by
  have scaled : area = ((ENNReal.ofReal period)⁻¹) ^ 2 •
      Measure.pi (fun _ : Fin 2 => volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    unfold area
    apply Measure.pi_eq
    intro s _hs
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Fin.prod_univ_two,
      axisMeasure]
    ring
  have restricted : Measure.pi (fun _ : Fin 2 => volume.restrict (Ioc (-Real.pi) Real.pi)) =
      (volume : Measure Point).restrict centeredCell := by
    rw [MeasureTheory.volume_pi, centeredCell, Measure.restrict_pi_pi]
  rw [scaled, restricted]

theorem disk_area : area.real disk = 1 / (4 * Real.pi) := by
  rw [measureReal_def, area_eq_normalized_restrict, Measure.smul_apply,
    Measure.restrict_apply disk_measurable, inter_eq_left.mpr disk_subset_centeredCell,
    disk_volume]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  unfold period
  field_simp
  ring

theorem kernel_nonneg (x : Point) : 0 ≤ kernel x := by
  by_cases hx : x ∈ disk <;> simp [kernel, hx, Real.pi_pos.le]

theorem kernel_memLp : MemLp kernel 2 area := by
  apply MemLp.of_bound ((measurable_const.indicator disk_measurable).aestronglyMeasurable)
    (4 * Real.pi)
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ disk
  · simp [hx, abs_of_pos Real.pi_pos]
  · simp [hx, Real.pi_pos.le]

theorem kernel_mass : (∫ x, kernel x ∂area) = 1 := by
  rw [kernel, integral_indicator_const _ disk_measurable, disk_area, smul_eq_mul]
  field_simp

theorem kernel_square_integral : (∫ x, kernel x ^ 2 ∂area) = 4 * Real.pi := by
  have identity : (fun x => kernel x ^ 2) = disk.indicator (fun _ => (4 * Real.pi) ^ 2) := by
    funext x
    by_cases hx : x ∈ disk <;> simp [kernel, hx]
  rw [identity, integral_indicator_const _ disk_measurable, disk_area, smul_eq_mul]
  field_simp

theorem scalar_l2_norm (q : Point → ℝ) (hq : MemLp q 2 area) :
    ‖hq.toLp q‖ = Real.sqrt (∫ x, q x ^ 2 ∂area) := by
  rw [Lp.norm_toLp, hq.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

theorem scalar_l2_norm_sq (q : Point → ℝ) (hq : MemLp q 2 area) :
    ‖hq.toLp q‖ ^ 2 = ∫ x, q x ^ 2 ∂area := by
  rw [scalar_l2_norm, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem kernel_l2_norm_sq : ‖kernel_memLp.toLp kernel‖ ^ 2 = 4 * Real.pi := by
  rw [scalar_l2_norm_sq, kernel_square_integral]

/-- The normalized kernel computes the physical-area average over the complete
unit disk centered at the origin. No selected periodic fragment is discarded. -/
theorem observation_eq_physical_average (q : Point → ℝ) :
    observation q = Real.pi⁻¹ * ∫ x in disk, q x := by
  have identity : (fun x => kernel x * q x) = fun x =>
      (4 * Real.pi) * disk.indicator q x := by
    funext x
    by_cases hx : x ∈ disk <;> simp [kernel, hx]
  rw [observation, identity, integral_const_mul, integral_indicator disk_measurable,
    area_eq_normalized_restrict, Measure.restrict_smul,
    Measure.restrict_restrict disk_measurable,
    inter_eq_left.mpr disk_subset_centeredCell, integral_smul_measure]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, smul_eq_mul]
  unfold period
  field_simp
  ring

theorem observation_integrable (q : Point → ℝ) (hq : MemLp q 2 area) :
    Integrable (fun x => kernel x * q x) area := by
  exact memLp_one_iff_integrable.mp (hq.mul kernel_memLp)

theorem observation_pairing_le (q : Point → ℝ) (hq : MemLp q 2 area) :
    |observation q| ≤ ‖kernel_memLp.toLp kernel‖ * ‖hq.toLp q‖ := by
  have holder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using kernel_memLp)
    (by simpa only [ENNReal.ofReal_ofNat] using hq)
  have product_bound : (∫ x, ‖kernel x‖ * ‖q x‖ ∂area) ≤
      ‖kernel_memLp.toLp kernel‖ * ‖hq.toLp q‖ := by
    rw [scalar_l2_norm, scalar_l2_norm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two, one_div, Real.norm_eq_abs, sq_abs] using holder
  calc
    _ = ‖∫ x, kernel x * q x ∂area‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖kernel x * q x‖ ∂area := norm_integral_le_integral_norm _
    _ = ∫ x, ‖kernel x‖ * ‖q x‖ ∂area := by simp only [norm_mul]
    _ ≤ _ := product_bound

theorem observation_square_le (q : Point → ℝ) (hq : MemLp q 2 area) :
    observation q ^ 2 ≤ (4 * Real.pi) * ∫ x, q x ^ 2 ∂area := by
  have squared := pow_le_pow_left₀ (abs_nonneg _) (observation_pairing_le q hq) 2
  simpa only [sq_abs, mul_pow, scalar_l2_norm_sq, kernel_square_integral] using squared

theorem four_pi_le_observationNormSquared : 4 * Real.pi ≤ observationNormSquared := by
  unfold observationNormSquared
  linarith [Real.pi_lt_d6]

/-- The observation constant is proved; interpreting `e` as the physical
relative energy and establishing height coercivity remain explicit premises. -/
theorem observation_energy_bound (q : Point → ℝ) (hq : MemLp q 2 area)
    {rho g e : ℝ} (hrho : 0 ≤ rho) (hg : 0 ≤ g)
    (height_coercivity : rho * g * (∫ x, q x ^ 2 ∂area) ≤ e) :
    observation q ^ 2 * rho * g ≤ observationNormSquared * e := by
  have energy_nonneg : 0 ≤ e :=
    (mul_nonneg (mul_nonneg hrho hg) (integral_nonneg (fun _ => sq_nonneg _))).trans
      height_coercivity
  calc
    _ ≤ (4 * Real.pi) * (rho * g * (∫ x, q x ^ 2 ∂area)) := by
      have scaled := mul_le_mul_of_nonneg_right (observation_square_le q hq)
        (mul_nonneg hrho hg)
      nlinarith only [scaled]
    _ ≤ (4 * Real.pi) * e :=
      mul_le_mul_of_nonneg_left height_coercivity (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right four_pi_le_observationNormSquared energy_nonneg

end

end Navier.Semantics.TractionCapStationaryFootprint

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.DiskSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.DiskSpace

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.centeredCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.centeredCell

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observationNormSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observationNormSquared

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.centeredCell_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.centeredCell_measurable

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_isClosed

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_measurable

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_subset_centeredCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_subset_centeredCell

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_volume

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_area

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_nonneg

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_memLp

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_mass

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm_sq

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_l2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_l2_norm_sq

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_integrable

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_pairing_le

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_square_le

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound
