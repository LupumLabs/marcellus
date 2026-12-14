import Navier.Semantics.FreeSurfacePerspectiveLocalError
import Navier.Semantics.FreeSurfacePerspectivePullback

/-! Fixed-time, statewise squared primary-point errors in an explicitly
area-dominated compared measure. The actual hit Jacobian and physical-cell
cover transport the local height discrepancy. Original normalization is
separate from the compared submeasure; no optical response is concluded. -/

namespace Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback

open Set MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera FreeSurfaceOpticalHeight
  FreeSurfacePerspectivePullback FreeSurfacePerspectivePullbackCells FreeSurfacePerspectiveLocalError
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {η ζ : Horizontal → ℝ} {gradientη gradientζ : Horizontal → Horizontal}
  {Pη Pζ : ℝ≥0} {lowerη upperη lowerζ upperζ D : ℝ}

/-- Reuse the identical physical sensor geometry with the candidate's
independently admitted slope and contraction. -/
def candidateSensor (s : SensorRegion Pη D) (contract : (s.a0:ℝ)*(Pζ:ℝ) < 1) :
    SensorRegion Pζ D where
  aperture := s.aperture
  region := s.region
  measurable := s.measurable
  a0 := s.a0
  look := s.look
  contraction := contract

/-- The proved primary point on the original sensor region, zero elsewhere. -/
def surfacePoint (g : GraphData η gradientη Pη lowerη upperη D) (s : SensorRegion Pη D) :
    Horizontal → Cartesian :=
  s.region.indicator (fun u => lift (hit g s u) (η (hit g s u)))

theorem surfacePoint_eq_primary (g : GraphData η gradientη Pη lowerη upperη D)
    (s : SensorRegion Pη D) {u : Horizontal} (hu : u ∈ s.region) :
    surfacePoint g s u = primaryPoint (cameraAdmission g s u hu) := by
  have root := sub_eq_zero.mp (primaryHeight_spec (cameraAdmission g s u hu)).2
  simp only [surfacePoint,indicator_of_mem hu,hit,dif_pos hu,primaryPoint,horizontal_lift]
  congr 1
  exact root.symm

theorem surfacePoint_measurable (g : GraphData η gradientη Pη lowerη upperη D)
    (s : SensorRegion Pη D) : Measurable (surfacePoint g s) := by
  have spatial := hit_measurable g s
  have height := (graph_lipschitz g).continuous.measurable.comp spatial
  have coordinate (i : Fin 2) : Measurable (fun u => hit g s u i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) i).measurable.comp spatial
  have lifted : Measurable (fun u => lift (hit g s u) (η (hit g s u))) := by
    unfold lift
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · simpa using coordinate 0
    · simpa using coordinate 1
    · simpa [Function.comp_def] using height
  exact lifted.indicator s.measurable

def positionFactor (a : ℝ≥0) (P : ℝ≥0) : ℝ := (1+(a:ℝ)^2)/(1-(a:ℝ)*(P:ℝ))^2

theorem positionFactor_nonnegative (a P : ℝ≥0) : 0 ≤ positionFactor a P := by
  unfold positionFactor
  exact div_nonneg (by positivity) (sq_nonneg _)

/-- The local squared discrepancy is evaluated at the actual hit; only the
candidate contraction appears in its perturbation factor. -/
theorem surfacePoint_squared_le
    (gη : GraphData η gradientη Pη lowerη upperη D)
    (gζ : GraphData ζ gradientζ Pζ lowerζ upperζ D)
    (s : SensorRegion Pη D) (contract : (s.a0:ℝ)*(Pζ:ℝ) < 1) (u : Horizontal) :
    ‖surfacePoint gη s u-surfacePoint gζ (candidateSensor s contract) u‖^2 ≤
      positionFactor s.a0 Pζ * (η (hit gη s u)-ζ (hit gη s u))^2 := by
  by_cases hu : u ∈ s.region
  · have actual := primary_point_displacement_at_actual
      (cameraAdmission gη s u hu) (cameraAdmission gζ (candidateSensor s contract) u hu)
    have squared := pow_le_pow_left₀ (norm_nonneg _) actual 2
    have rootSquare : Real.sqrt (1+(s.a0:ℝ)^2)^2 = 1+(s.a0:ℝ)^2 := Real.sq_sqrt (by positivity)
    rw [surfacePoint_eq_primary gη s hu,
      surfacePoint_eq_primary gζ (candidateSensor s contract) hu]
    simp only [hit,dif_pos hu]
    convert squared using 1 <;> first
    | rfl
    | simp only [candidateSensor,positionFactor,div_pow,mul_pow,rootSquare,sq_abs]; ring
  · simpa only [surfacePoint,indicator_of_notMem hu,candidateSensor,sub_self,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
      mul_nonneg (positionFactor_nonnegative s.a0 Pζ) (sq_nonneg (η (hit gη s u)-ζ (hit gη s u)))

/-- Unnormalized physical squared-error factor. The Jacobian and periodic
cell count belong to the actual graph's selected hit image. -/
def geometryFactor (Pη Pζ : ℝ≥0) (upper D : ℝ) (a : ℝ≥0) (L0 : ℝ)
    (centers : Finset Horizontal) : ℝ :=
  positionFactor a Pζ * jPlus Pη upper D a * (centers.card:ℝ) * fundamentalArea L0

theorem squared_error_integrable
    {L0 : ℝ} (hL : 0 < L0)
    (gη : GraphData η gradientη Pη lowerη upperη D)
    (gζ : GraphData ζ gradientζ Pζ lowerζ upperζ D)
    (s : SensorRegion Pη D) (contract : (s.a0:ℝ)*(Pζ:ℝ) < 1)
    (centers : Finset Horizontal)
    (cover : CellCover L0 centers (selected s.aperture D η s.region))
    (ν : Measure Horizontal) (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region) :
    Integrable (fun u => ‖surfacePoint gη s u-surfacePoint gζ (candidateSensor s contract) u‖^2) ν := by
  have continuousError : Continuous (fun X => (η X-ζ X)^2) :=
    ((graph_lipschitz gη).continuous.sub (graph_lipschitz gζ).continuous).pow 2
  have pulled := integrableOn_pullback hL gη s centers cover _ continuousError
  have weighted : Integrable (fun u => positionFactor s.a0 Pζ *
      (η (hit gη s u)-ζ (hit gη s u))^2) (H • volume.restrict s.region) :=
    (pulled.const_mul _).smul_measure_nnreal
  apply (weighted.mono_measure density).mono'
    (((surfacePoint_measurable gη s).sub
      (surfacePoint_measurable gζ (candidateSensor s contract))).norm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ (fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact surfacePoint_squared_le gη gζ s contract u)

theorem squared_error_integral_le
    {L0 : ℝ} (hL : 0 < L0)
    (gη : GraphData η gradientη Pη lowerη upperη D)
    (gζ : GraphData ζ gradientζ Pζ lowerζ upperζ D)
    (s : SensorRegion Pη D) (contract : (s.a0:ℝ)*(Pζ:ℝ) < 1)
    (centers : Finset Horizontal)
    (cover : CellCover L0 centers (selected s.aperture D η s.region))
    (periodic : PeriodicPhysical L0 (fun X => (η X-ζ X)^2))
    (ν : Measure Horizontal) (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region) :
    (∫ u, ‖surfacePoint gη s u-surfacePoint gζ (candidateSensor s contract) u‖^2 ∂ν) ≤
      (H:ℝ) * geometryFactor Pη Pζ upperη D s.a0 L0 centers *
        (∫ x, (η (physicalPoint L0 x)-ζ (physicalPoint L0 x))^2 ∂TractionCapStationaryMoments.area) := by
  have continuousError : Continuous (fun X => (η X-ζ X)^2) :=
    ((graph_lipschitz gη).continuous.sub (graph_lipschitz gζ).continuous).pow 2
  have pulled := integrableOn_pullback hL gη s centers cover _ continuousError
  have weighted := (pulled.const_mul (positionFactor s.a0 Pζ)).smul_measure_nnreal (c:=H)
  have first := integral_mono_ae (squared_error_integrable hL gη gζ s contract centers cover ν H density)
    (weighted.mono_measure density) (ae_of_all _ (surfacePoint_squared_le gη gζ s contract))
  have second := integral_mono_measure density
    (ae_of_all _ (fun u => mul_nonneg (positionFactor_nonnegative _ _) (sq_nonneg _))) weighted
  have transported := periodic_pullback_le hL gη s centers cover _ continuousError
    (fun _ => sq_nonneg _) periodic
  have last := mul_le_mul_of_nonneg_left transported
    (mul_nonneg H.coe_nonneg (positionFactor_nonnegative s.a0 Pζ))
  have combined := first.trans second
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,integral_const_mul] at combined
  unfold geometryFactor
  nlinarith only [combined,last]

/-- The denominator is the entire original measure, even for partial or zero
comparison. Density domination supplies no bound on the omitted contribution. -/
theorem original_normalized_squared_error_le
    {L0 : ℝ} (hL : 0 < L0)
    (gη : GraphData η gradientη Pη lowerη upperη D)
    (gζ : GraphData ζ gradientζ Pζ lowerζ upperζ D)
    (s : SensorRegion Pη D) (contract : (s.a0:ℝ)*(Pζ:ℝ) < 1)
    (centers : Finset Horizontal)
    (cover : CellCover L0 centers (selected s.aperture D η s.region))
    (periodic : PeriodicPhysical L0 (fun X => (η X-ζ X)^2))
    (original ν : Measure Horizontal) [IsFiniteMeasure original]
    (originalPositive : 0 < original.real univ) (_compared : ν ≤ original)
    (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region) :
    (∫ u, ‖surfacePoint gη s u-surfacePoint gζ (candidateSensor s contract) u‖^2 ∂ν) /
        original.real univ ≤
      ((H:ℝ) * geometryFactor Pη Pζ upperη D s.a0 L0 centers *
        (∫ x, (η (physicalPoint L0 x)-ζ (physicalPoint L0 x))^2 ∂TractionCapStationaryMoments.area)) /
          original.real univ :=
  div_le_div_of_nonneg_right
    (squared_error_integral_le hL gη gζ s contract centers cover periodic ν H density) originalPositive.le

end
end Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.candidateSensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.candidateSensor
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint_eq_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint_eq_primary
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint_measurable
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.positionFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.positionFactor
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.positionFactor_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.positionFactor_nonnegative
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint_squared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.surfacePoint_squared_le
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.geometryFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.geometryFactor
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.squared_error_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.squared_error_integrable
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.squared_error_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.squared_error_integral_le
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.original_normalized_squared_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback.original_normalized_squared_error_le
