import Navier.Semantics.FreeSurfaceWeightedObservationMeasure
import Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution

/-! Physical point samples and original-mass finite-square errors for weighted solutions. -/

namespace Navier.Semantics.FreeSurfaceWeightedObservation

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedSquareBand
open FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfaceWeightedObservationMeasure
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

section NormalizedErrors
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (o : Observation Ω a b)

def E2 (F : Ω → SlopeVector) : ℝ := (∫ z, ‖F z‖ ^ 2 ∂o.retained) / o.mass
def E1 (F : Ω → SlopeVector) : ℝ := (∫ z, ‖F z‖ ∂o.retained) / o.mass

theorem E2_nonnegative (F : Ω → SlopeVector) : 0 ≤ E2 o F :=
  div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) o.mass_pos.le

theorem E1_nonnegative (F : Ω → SlopeVector) : 0 ≤ E1 o F :=
  div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) o.mass_pos.le

theorem E2_class {F : Ω → SlopeVector} (hF : MemLp F 2 o.retained) :
    E2 o F = ‖hF.toLp F‖ ^ 2 / o.mass := by
  rw [E2, FreeSurfaceCamera.integral_norm_sq_toLp hF]

theorem E1_sq_le_fraction_E2 {F : Ω → SlopeVector} (hF : MemLp F 2 o.retained) :
    E1 o F ^ 2 ≤ o.fraction * E2 o F := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : Ω => zero_le_one))
    (Eventually.of_forall (fun z => norm_nonneg (F z)))
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp _ 2 o.retained))
    (by simpa only [ENNReal.ofReal_ofNat] using hF.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at holder
  have square := (sq_le_sq₀ (integral_nonneg (fun z => norm_nonneg (F z)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr holder
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ o.retained.real univ by positivity),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at square
  change ((∫ z, ‖F z‖ ∂o.retained) / o.mass) ^ 2 ≤
    (o.retained.real univ / o.mass) * ((∫ z, ‖F z‖ ^ 2 ∂o.retained) / o.mass)
  rw [div_pow]
  apply (div_le_div_of_nonneg_right square (sq_nonneg o.mass)).trans_eq
  ring

theorem E2_le_cap {F : Ω → SlopeVector} (hF : MemLp F 2 o.retained) (C : ℝ)
    (bound : ∀ᵐ z ∂o.retained, ‖F z‖ ^ 2 ≤ C) : E2 o F ≤ o.fraction * C := by
  have integralBound := integral_mono_ae ((memLp_two_iff_integrable_sq_norm hF.1).mp hF)
    (integrable_const C) bound
  simp only [integral_const, smul_eq_mul] at integralBound
  exact (div_le_div_of_nonneg_right integralBound o.mass_pos.le).trans_eq (by
    unfold Observation.fraction; ring)

theorem E1_le_cap {F : Ω → SlopeVector} (hF : MemLp F 2 o.retained) (C : ℝ)
    (bound : ∀ᵐ z ∂o.retained, ‖F z‖ ≤ C) : E1 o F ≤ o.fraction * C := by
  have integralBound := integral_mono_ae (hF.norm.integrable (by norm_num))
    (integrable_const C) bound
  simp only [integral_const, smul_eq_mul] at integralBound
  exact (div_le_div_of_nonneg_right integralBound o.mass_pos.le).trans_eq (by
    unfold Observation.fraction; ring)

end NormalizedErrors

section Solution
variable {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
variable (solution : Solution f initial)

/-- Only the clipped extension is evaluated outside the actual interval. -/
def jointField : ℝ × Horizontal → SlopeVector :=
  fun z => slopeTrace solution (FreeSurfaceCamera.clip a b z.1) z.2

def sampleField {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b) : Ω → SlopeVector :=
  fun z => slopeTrace solution (o.time z) (o.hit z)

def finiteField {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b) (R : ℕ) : Ω → SlopeVector :=
  fun z => finiteGradient p (squareBand R) ((erasedSolution solution).trace (o.time z)) (o.hit z)

def tailField {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b) (R : ℕ) : Ω → SlopeVector :=
  sampleField solution o - finiteField solution o R

theorem continuous_jointField (ordered : a ≤ b) : Continuous (jointField solution) := by
  have ht : Continuous (fun t => slopeTrace solution (FreeSurfaceCamera.clip a b t)) :=
    (continuous_slopeTrace solution).comp_continuous (FreeSurfaceCamera.clip_continuous a b)
      (FreeSurfaceCamera.clip_inside ordered)
  exact (ht.comp continuous_fst).eval continuous_snd

theorem jointField_eq {t : ℝ} (inside : t ∈ Icc a b) (x : Horizontal) :
    jointField solution (t, x) = slopeTrace solution t x := by
  simp only [jointField, FreeSurfaceCamera.clip_eq inside]

theorem jointField_initial (ordered : a ≤ b) (x : Horizontal) :
    jointField solution (a, x) = pointSlope p initial x := by
  rw [jointField_eq solution ⟨le_rfl, ordered⟩, initial_slopeTrace]

theorem jointField_end (ordered : a ≤ b) (x : Horizontal) :
    jointField solution (b, x) = slopeTrace solution b x :=
  jointField_eq solution ⟨ordered, le_rfl⟩ x

theorem finiteField_literal {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (R : ℕ) (z : Ω) :
    finiteField solution o R z =
      pointSlope p (truncate (squareBand R) (trace solution (o.time z))) (o.hit z) :=
  (pointSlope_finite p _ _ _).symm

theorem slopeTrace_sq_bound (ordered : a < b) {t : ℝ} (inside : t ∈ Icc a b) :
    ‖slopeTrace solution t‖ ^ 2 ≤ tailFactor p 0 * energyBudget f initial := by
  have bound := uniform_slope_tail_sq ordered solution 0 t inside
  have empty : truncate (squareBand 0) (trace solution t) = 0 := by
    rw [squareBand_zero]; rfl
  simpa only [empty, map_zero, sub_zero] using bound

theorem jointField_sq_bound (ordered : a < b) (z : ℝ × Horizontal) :
    ‖jointField solution z‖ ^ 2 ≤ tailFactor p 0 * energyBudget f initial :=
  (pow_le_pow_left₀ (norm_nonneg _) ((slopeTrace solution _).norm_coe_le_norm z.2) 2).trans
    (slopeTrace_sq_bound solution ordered (FreeSurfaceCamera.clip_inside ordered.le z.1))

theorem jointField_norm_bound (ordered : a < b) (z : ℝ × Horizontal) :
    ‖jointField solution z‖ ≤ Real.sqrt (tailFactor p 0 * energyBudget f initial) :=
  (Real.le_sqrt (norm_nonneg _) (by
    exact (sq_nonneg _).trans (jointField_sq_bound solution ordered z))).mpr
      (jointField_sq_bound solution ordered z)

theorem jointField_memLp (ordered : a < b) (μ : Measure (ℝ × Horizontal)) [IsFiniteMeasure μ] :
    MemLp (jointField solution) 2 μ :=
  MemLp.of_bound (continuous_jointField solution ordered.le).aestronglyMeasurable _
    (Eventually.of_forall (jointField_norm_bound solution ordered))

theorem sampleField_ae {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b) :
    sampleField solution o =ᵐ[o.original] fun z => jointField solution (o.time z, o.hit z) := by
  filter_upwards [o.time_inside] with z hz
  exact (jointField_eq solution hz _).symm

theorem sampleField_memLp_original {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) : MemLp (sampleField solution o) 2 o.original := by
  have measurable := (continuous_jointField solution ordered.le).measurable.comp
    (o.time_measurable.prodMk o.hit_measurable)
  have clipped : MemLp (fun z => jointField solution (o.time z, o.hit z)) 2 o.original :=
    MemLp.of_bound measurable.aestronglyMeasurable _
      (Eventually.of_forall (fun z => jointField_norm_bound solution ordered _))
  exact MemLp.ae_eq (sampleField_ae solution o).symm clipped

theorem sampleField_memLp {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) : MemLp (sampleField solution o) 2 o.retained :=
  (sampleField_memLp_original solution o ordered).mono_measure o.le_original

def sampledSlope {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) : Lp SlopeVector 2 o.retained :=
  (sampleField_memLp solution o ordered).toLp (sampleField solution o)

theorem sampledSlope_ae {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) : sampledSlope solution o ordered =ᵐ[o.retained] sampleField solution o :=
  (sampleField_memLp solution o ordered).coeFn_toLp

theorem tailField_sq_bound {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) :
    ∀ᵐ z ∂o.original, ‖tailField solution o R z‖ ^ 2 ≤ tailFactor p R * energyBudget f initial := by
  filter_upwards [o.time_inside] with z hz
  rw [tailField, Pi.sub_apply, finiteField_literal]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((slopeTrace solution (o.time z) - pointSlope p (truncate (squareBand R)
      (trace solution (o.time z)))).norm_coe_le_norm (o.hit z)) 2).trans
    (uniform_slope_tail_sq ordered solution R (o.time z) hz)

theorem tailField_memLp_original {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) : MemLp (tailField solution o R) 2 o.original := by
  have finiteContinuous := FreeSurfaceCamera.finiteGradient_joint_continuous p (squareBand R)
    (FreeSurfaceCamera.clippedTrace_continuous ordered.le (erasedSolution solution))
  have measurable := ((continuous_jointField solution ordered.le).sub finiteContinuous).measurable.comp
    (o.time_measurable.prodMk o.hit_measurable)
  have same : tailField solution o R =ᵐ[o.original] fun z =>
      jointField solution (o.time z, o.hit z) - finiteGradient p (squareBand R)
        (FreeSurfaceCamera.clippedTrace (erasedSolution solution) (o.time z)) (o.hit z) := by
    filter_upwards [o.time_inside] with z hz
    simp only [tailField, Pi.sub_apply, sampleField, finiteField, jointField_eq solution hz,
      FreeSurfaceCamera.clippedTrace_eq _ hz]
  have aeMeasurable := measurable.aestronglyMeasurable.congr same.symm
  apply MemLp.of_bound aeMeasurable (Real.sqrt (tailFactor p R * energyBudget f initial))
  filter_upwards [tailField_sq_bound solution o ordered R] with z hz
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hz)).mpr hz

theorem tailField_memLp {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) : MemLp (tailField solution o R) 2 o.retained :=
  (tailField_memLp_original solution o ordered R).mono_measure o.le_original

theorem finiteField_memLp {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) : MemLp (finiteField solution o R) 2 o.retained := by
  simpa only [tailField, sub_sub_cancel] using
    (sampleField_memLp solution o ordered).sub (tailField_memLp solution o ordered R)

def finiteSample {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) : Lp SlopeVector 2 o.retained :=
  (finiteField_memLp solution o ordered R).toLp (finiteField solution o R)

theorem finite_error_class {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) :
    E2 o (tailField solution o R) =
      ‖sampledSlope solution o ordered - finiteSample solution o ordered R‖ ^ 2 / o.mass := by
  rw [E2_class o (tailField_memLp solution o ordered R)]
  congr 3


theorem E2_tail {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) :
    E2 o (tailField solution o R) ≤ o.fraction * (4 / (p.1.surfaceTension * (1 + (R : ℝ) ^ 2))) *
      energyBudget f initial := by
  exact (E2_le_cap o (tailField_memLp solution o ordered R) _
    ((ae_mono o.le_original) (tailField_sq_bound solution o ordered R))).trans_eq (by
      unfold tailFactor; ring)

theorem E1_tail_sq {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) :
    E1 o (tailField solution o R) ^ 2 ≤ o.fraction * E2 o (tailField solution o R) :=
  E1_sq_le_fraction_E2 o (tailField_memLp solution o ordered R)

theorem tail_cutoff {Ω : Type*} [MeasurableSpace Ω] (o : Observation Ω a b)
    (ordered : a < b) (R : ℕ) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (cutoff : 4 * energyBudget f initial ≤ p.1.surfaceTension * (1 + (R : ℝ) ^ 2) * ε ^ 2) :
    E1 o (tailField solution o R) ≤ o.fraction * ε ∧
      E2 o (tailField solution o R) ≤ o.fraction * ε ^ 2 := by
  have bound : ∀ᵐ z ∂o.retained, ‖tailField solution o R z‖ ≤ ε := by
    filter_upwards [o.retained_time_inside] with z hz
    rw [tailField, Pi.sub_apply, finiteField_literal]
    exact ((slopeTrace solution (o.time z) - pointSlope p (truncate (squareBand R)
      (trace solution (o.time z)))).norm_coe_le_norm (o.hit z)).trans
      (uniform_tail_cutoff p (trace solution (o.time z)) R _ ε nonnegative
        (uniform_state_bound ordered solution (o.time z) hz) cutoff)
  exact ⟨E1_le_cap o (tailField_memLp solution o ordered R) ε bound,
    E2_le_cap o (tailField_memLp solution o ordered R) (ε ^ 2)
      (bound.mono (fun _ hz => pow_le_pow_left₀ (norm_nonneg _) hz 2))⟩

end Solution
end
end Navier.Semantics.FreeSurfaceWeightedObservation
