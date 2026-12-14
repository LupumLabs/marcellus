import Navier.Semantics.FreeSurfacePerspectiveCamera
import Navier.Semantics.FreeSurfaceOpticalHeight
import Navier.Semantics.FreeSurfacePerspectivePullbackCells
import Mathlib.MeasureTheory.Function.Jacobian

/-! Physical projected-area pullback for the actual finite-distance primary
hit. The inverse sensor chart is used only on its selected preimage; no global
inverse or input density certificate is assumed. Periodic coverage is finite
coverage by full physical cells, and never changes sensor normalization. -/

namespace Navier.Semantics.FreeSurfacePerspectivePullback

open Set MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera FreeSurfaceOpticalHeight
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure GraphData (η : Horizontal → ℝ) (gradient : Horizontal → Horizontal)
    (P : ℝ≥0) (lower upper D : ℝ) : Prop where
  camera_pos : 0 < D
  ordered : lower ≤ upper
  lower_bound : ∀ X, lower ≤ η X
  upper_bound : ∀ X, η X ≤ upper
  below_camera : upper < D
  derivative : ∀ X, HasFDerivAt η (innerSL ℝ (gradient X)) X
  continuous_gradient : Continuous gradient
  slope : ∀ X, ‖gradient X‖ ≤ (P:ℝ)

structure SensorRegion (P : ℝ≥0) (D : ℝ) where
  aperture : Horizontal
  region : Set Horizontal
  measurable : MeasurableSet region
  a0 : ℝ≥0
  look : ∀ u ∈ region, ‖u-aperture‖/D ≤ (a0:ℝ)
  contraction : (a0:ℝ)*(P:ℝ) < 1

def inverseChart (b : Horizontal) (D : ℝ) (η : Horizontal → ℝ) (X : Horizontal) : Horizontal :=
  b+(D/(D-η X)) • (X-b)

def chartDerivative (b : Horizontal) (D : ℝ) (η : Horizontal → ℝ)
    (gradient : Horizontal → Horizontal) (X : Horizontal) : Horizontal →L[ℝ] Horizontal :=
  (D/(D-η X)) • ContinuousLinearMap.id ℝ Horizontal +
    (D/(D-η X)^2) • (innerSL ℝ (gradient X)).smulRight (X-b)

def selected (b : Horizontal) (D : ℝ) (η : Horizontal → ℝ) (U : Set Horizontal) : Set Horizontal :=
  inverseChart b D η ⁻¹' U

def jPlus (P : ℝ≥0) (upper D : ℝ) (a0 : ℝ≥0) : ℝ :=
  (D/(D-upper))^2*(1+(a0:ℝ)*(P:ℝ))

variable {η : Horizontal → ℝ} {gradient : Horizontal → Horizontal}
  {P : ℝ≥0} {lower upper D : ℝ}

def sensorCamera (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) : Camera := ⟨u,s.aperture,D,g.camera_pos⟩

theorem graph_lipschitz (g : GraphData η gradient P lower upper D) : LipschitzWith P η :=
  lipschitz_of_gradient η gradient P g.derivative g.slope

def cameraAdmission (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) (hu : u ∈ s.region) :
    FreeSurfacePerspectiveCamera.GraphAdmission (sensorCamera g s u) η P lower upper s.a0 :=
  ⟨graph_lipschitz g,g.ordered,g.lower_bound,g.upper_bound,g.below_camera,
    s.a0.coe_nonneg,s.look u hu,s.contraction⟩

/-- Outside the original sensor region the value is zero, without adding mass. -/
def hit (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) : Horizontal := by
  classical
  exact if hu : u ∈ s.region then horizontal (primaryPoint (cameraAdmission g s u hu)) else 0

theorem gap_pos (g : GraphData η gradient P lower upper D) (X : Horizontal) : 0 < D-η X := by
  linarith [g.upper_bound X,g.below_camera]

theorem inverseChart_continuous (g : GraphData η gradient P lower upper D) (b : Horizontal) :
    Continuous (inverseChart b D η) := by
  apply continuous_const.add
  exact (continuous_const.div (continuous_const.sub (graph_lipschitz g).continuous)
    (fun X => (gap_pos g X).ne')).smul (continuous_id.sub continuous_const)

theorem selected_measurable (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    MeasurableSet (selected s.aperture D η s.region) :=
  s.measurable.preimage (inverseChart_continuous g s.aperture).measurable

theorem chart_ray_identity (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (X : Horizontal) :
    rayHorizontal (sensorCamera g s (inverseChart s.aperture D η X)) (η X) = X := by
  rw [rayHorizontal_physical]
  have scalar : (1-η X/D)*(D/(D-η X))=1 := by
    field_simp [g.camera_pos.ne',(gap_pos g X).ne']
  change s.aperture+(1-η X/D) • ((s.aperture+(D/(D-η X)) • (X-s.aperture))-s.aperture) = X
  rw [add_sub_cancel_left,smul_smul,scalar,one_smul]
  module

theorem inverseChart_hit (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u : Horizontal} (hu : u ∈ s.region) : inverseChart s.aperture D η (hit g s u) = u := by
  let admission := cameraAdmission g s u hu
  let z := primaryHeight admission
  have zr : z = η (rayHorizontal (sensorCamera g s u) z) :=
    sub_eq_zero.mp (primaryHeight_spec admission).2
  have zd : D-z ≠ 0 := by
    have hz := (primaryHeight_spec admission).1.2
    have hd := g.below_camera
    change z ≤ upper at hz
    linarith
  have scalar : D/(D-z)*(1-z/D)=1 := by
    field_simp [g.camera_pos.ne',zd]
  rw [hit,dif_pos hu]
  simp only [primaryPoint,horizontal_lift]
  change inverseChart s.aperture D η (rayHorizontal (sensorCamera g s u) z)=u
  unfold inverseChart
  rw [← zr,rayHorizontal_physical]
  change s.aperture+(D/(D-z)) • ((s.aperture+(1-z/D) • (u-s.aperture))-s.aperture)=u
  rw [add_sub_cancel_left,smul_smul,scalar,one_smul]
  module

theorem hit_inverseChart (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {X : Horizontal} (hX : X ∈ selected s.aperture D η s.region) :
    hit g s (inverseChart s.aperture D η X) = X := by
  let u := inverseChart s.aperture D η X
  have hu : u ∈ s.region := hX
  have root : FreeSurfacePerspectiveCamera.residual (sensorCamera g s u) η (η X)=0 := by
    rw [FreeSurfacePerspectiveCamera.residual,chart_ray_identity g s]
    exact sub_self _
  have same : primaryHeight (cameraAdmission g s u hu)=η X :=
    (residual_strictMono (cameraAdmission g s u hu)).injective
      ((primaryHeight_spec (cameraAdmission g s u hu)).2.trans root.symm)
  rw [hit,dif_pos hu]
  simp only [primaryPoint,horizontal_lift]
  rw [same]
  exact chart_ray_identity g s X

theorem chart_injOn_selected (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    InjOn (inverseChart s.aperture D η) (selected s.aperture D η s.region) := by
  intro X hX Y hY same
  calc
    X = hit g s (inverseChart s.aperture D η X) := (hit_inverseChart g s hX).symm
    _ = hit g s (inverseChart s.aperture D η Y) := congrArg (hit g s) same
    _ = Y := hit_inverseChart g s hY

theorem chart_image_selected (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    inverseChart s.aperture D η '' selected s.aperture D η s.region = s.region := by
  apply Subset.antisymm
  · rintro _ ⟨X,hX,rfl⟩
    exact hX
  · intro u hu
    refine ⟨hit g s u,?_,inverseChart_hit g s hu⟩
    change inverseChart s.aperture D η (hit g s u) ∈ s.region
    rw [inverseChart_hit g s hu]
    exact hu

theorem chart_hasFDerivAt (g : GraphData η gradient P lower upper D) (b X : Horizontal) :
    HasFDerivAt (inverseChart b D η) (chartDerivative b D η gradient X) X := by
  have gap := (g.derivative X).const_sub D
  have inv := (hasDerivAt_inv (gap_pos g X).ne').comp_hasFDerivAt X gap
  have scale := inv.const_mul D
  have scalar : HasFDerivAt (fun Y => D/(D-η Y))
      ((D/(D-η X)^2) • innerSL ℝ (gradient X)) X := by
    simpa [div_eq_mul_inv,smul_smul] using scale
  have position := (hasFDerivAt_id (𝕜 := ℝ) X).sub_const b
  have product := scalar.smul position
  have result := product.const_add b
  convert! result using 1
  ext v
  simp [chartDerivative,ContinuousLinearMap.smulRight_apply,smul_smul]

private theorem det_rank_one (s t : ℝ) (q v : Horizontal) :
    (s • ContinuousLinearMap.id ℝ Horizontal + t • (innerSL ℝ q).smulRight v).det =
      s^2+s*t*inner ℝ q v := by
  change LinearMap.det (s • ContinuousLinearMap.id ℝ Horizontal +
    t • (innerSL ℝ q).smulRight v).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,
    EuclideanSpace.basisFun_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem chartDerivative_det (g : GraphData η gradient P lower upper D) (b X : Horizontal) :
    (chartDerivative b D η gradient X).det =
      (D/(D-η X))^2*(1+inner ℝ (gradient X) (X-b)/(D-η X)) := by
  rw [chartDerivative,det_rank_one]
  field_simp [(gap_pos g X).ne']

theorem selected_ray_bound (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {X : Horizontal} (hX : X ∈ selected s.aperture D η s.region) :
    ‖X-s.aperture‖/(D-η X) ≤ (s.a0:ℝ) := by
  have look := s.look (inverseChart s.aperture D η X) hX
  have hd := g.camera_pos.ne'
  have gap := gap_pos g X
  have factor : 0 < D/(D-η X) := div_pos g.camera_pos gap
  unfold inverseChart at look
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos factor] at look
  have same : D/(D-η X)*‖X-s.aperture‖/D = ‖X-s.aperture‖/(D-η X) := by field_simp
  rwa [same] at look

theorem selected_dot_bound (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {X : Horizontal} (hX : X ∈ selected s.aperture D η s.region) :
    |inner ℝ (gradient X) (X-s.aperture)/(D-η X)| ≤ (s.a0:ℝ)*(P:ℝ) := by
  have cauchy := abs_real_inner_le_norm (gradient X) (X-s.aperture)
  have bound := mul_le_mul (g.slope X) (selected_ray_bound g s hX)
    (div_nonneg (norm_nonneg _) (gap_pos g X).le) P.coe_nonneg
  rw [abs_div,abs_of_pos (gap_pos g X)]
  exact (div_le_div_of_nonneg_right cauchy (gap_pos g X).le).trans (by
    simpa only [mul_div_assoc,mul_comm] using bound)

theorem selected_jacobian_bounds (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {X : Horizontal} (hX : X ∈ selected s.aperture D η s.region) :
    0 < (chartDerivative s.aperture D η gradient X).det ∧
      (chartDerivative s.aperture D η gradient X).det ≤ jPlus P upper D s.a0 := by
  have dot := abs_le.mp (selected_dot_bound g s hX)
  have gap := gap_pos g X
  have minimum : 0 < D-upper := sub_pos.mpr g.below_camera
  have frac : D/(D-η X) ≤ D/(D-upper) :=
    div_le_div_of_nonneg_left g.camera_pos.le minimum (by linarith [g.upper_bound X])
  have squared := pow_le_pow_left₀ (div_nonneg g.camera_pos.le gap.le) frac 2
  have bracket : 0 < 1+inner ℝ (gradient X) (X-s.aperture)/(D-η X) := by
    linarith [s.contraction,dot.1]
  rw [chartDerivative_det g]
  constructor
  · exact mul_pos (sq_pos_of_pos (div_pos g.camera_pos gap)) bracket
  · exact mul_le_mul squared (by linarith [dot.2]) bracket.le (by positivity)

theorem chart_measurableEmbedding (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    MeasurableEmbedding ((selected s.aperture D η s.region).restrict (inverseChart s.aperture D η)) :=
  measurableEmbedding_of_fderivWithin (selected_measurable g s)
    (fun X _hX => (chart_hasFDerivAt g s.aperture X).hasFDerivWithinAt)
    (chart_injOn_selected g s)

theorem hit_measurable (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    Measurable (hit g s) := by
  classical
  by_cases empty : s.region = ∅
  · have same : hit g s = fun _ => 0 := by funext u; simp [hit,empty]
    rw [same]
    exact measurable_const
  · obtain ⟨u,hu⟩ := Set.nonempty_iff_ne_empty.mpr empty
    have hx : hit g s u ∈ selected s.aperture D η s.region := by
      change inverseChart s.aperture D η (hit g s u) ∈ s.region
      rw [inverseChart_hit g s hu]
      exact hu
    letI : Nonempty (selected s.aperture D η s.region) := ⟨⟨hit g s u,hx⟩⟩
    let emb := chart_measurableEmbedding g s
    let inverse : Horizontal → Horizontal := fun v => (emb.invFun v).val
    have mi : Measurable inverse := measurable_subtype_coe.comp emb.measurable_invFun
    have equal : hit g s = s.region.indicator inverse := by
      funext v
      by_cases hv : v ∈ s.region
      · have hval : hit g s v ∈ selected s.aperture D η s.region := by
          change inverseChart s.aperture D η (hit g s v) ∈ s.region
          rw [inverseChart_hit g s hv]
          exact hv
        have hi := emb.leftInverse_invFun (⟨hit g s v,hval⟩ : selected s.aperture D η s.region)
        have image : (selected s.aperture D η s.region).restrict (inverseChart s.aperture D η)
            ⟨hit g s v,hval⟩ = v := inverseChart_hit g s hv
        rw [image] at hi
        rw [Set.indicator_of_mem hv]
        exact (congrArg Subtype.val hi).symm
      · simp [hit,hv]
    rw [equal]
    exact mi.indicator s.measurable

/-- Change of variables on the actual selected hit image. Closed or half-open
sensor boundaries are allowed by measurability; no boundary mass is dropped. -/
theorem lintegral_pullback_identity (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (f : Horizontal → ℝ≥0∞) :
    (∫⁻ u in s.region, f (hit g s u)) =
      ∫⁻ X in selected s.aperture D η s.region,
        ENNReal.ofReal |(chartDerivative s.aperture D η gradient X).det| * f X := by
  have change := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Horizontal)
    (selected_measurable g s)
    (fun X _hX => (chart_hasFDerivAt g s.aperture X).hasFDerivWithinAt)
    (chart_injOn_selected g s) (fun u => f (hit g s u))
  rw [chart_image_selected g s] at change
  rw [change]
  apply setLIntegral_congr_fun (selected_measurable g s)
  intro X hX
  simp only [hit_inverseChart g s hX]

theorem lintegral_pullback_le (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (f : Horizontal → ℝ≥0∞) :
    (∫⁻ u in s.region, f (hit g s u)) ≤
      ENNReal.ofReal (jPlus P upper D s.a0)*∫⁻ X in selected s.aperture D η s.region, f X := by
  rw [lintegral_pullback_identity]
  calc
    _ ≤ ∫⁻ X in selected s.aperture D η s.region, ENNReal.ofReal (jPlus P upper D s.a0)*f X := by
      apply setLIntegral_mono' (selected_measurable g s)
      intro X hX
      have bounds := selected_jacobian_bounds g s hX
      apply mul_le_mul_left
      exact ENNReal.ofReal_le_ofReal (by simpa only [abs_of_pos bounds.1] using bounds.2)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem integral_pullback_identity (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (f : Horizontal → ℝ) :
    (∫ u in s.region, f (hit g s u)) =
      ∫ X in selected s.aperture D η s.region,
        |(chartDerivative s.aperture D η gradient X).det| * f X := by
  have change := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Horizontal)
    (selected_measurable g s)
    (fun X _hX => (chart_hasFDerivAt g s.aperture X).hasFDerivWithinAt)
    (chart_injOn_selected g s) (fun u => f (hit g s u))
  rw [chart_image_selected g s] at change
  rw [change]
  apply setIntegral_congr_fun (selected_measurable g s)
  intro X hX
  simp only [hit_inverseChart g s hX,smul_eq_mul]

theorem hit_image_region (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    hit g s '' s.region = selected s.aperture D η s.region := by
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    change inverseChart s.aperture D η (hit g s u) ∈ s.region
    rwa [inverseChart_hit g s hu]
  · intro X hX
    exact ⟨inverseChart s.aperture D η X,hX,hit_inverseChart g s hX⟩

theorem jPlus_pos (g : GraphData η gradient P lower upper D) (a0 : ℝ≥0) :
    0 < jPlus P upper D a0 := by
  have camera := g.camera_pos
  have gap : 0 < D-upper := sub_pos.mpr g.below_camera
  unfold jPlus
  positivity

theorem chartDerivative_det_continuous (g : GraphData η gradient P lower upper D)
    (b : Horizontal) : Continuous (fun X => (chartDerivative b D η gradient X).det) := by
  have gap : Continuous (fun X => D-η X) :=
    continuous_const.sub (graph_lipschitz g).continuous
  simp_rw [chartDerivative_det g]
  exact ((continuous_const.div gap (fun X => (gap_pos g X).ne')).pow 2).mul
    (continuous_const.add ((g.continuous_gradient.inner (continuous_id.sub continuous_const)).div
      gap (fun X => (gap_pos g X).ne')))

/-- The real integral bound includes integrability, rather than relying on the
default value of a nonintegrable Bochner integral. -/
theorem integrableOn_pullback {L0 : ℝ} (hL : 0 < L0)
    (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (centers : Finset Horizontal)
    (cover : FreeSurfacePerspectivePullbackCells.CellCover L0 centers
      (selected s.aperture D η s.region))
    (f : Horizontal → ℝ) (hf : Continuous f) :
    IntegrableOn (fun u => f (hit g s u)) s.region := by
  have weighted : Continuous (fun X => |(chartDerivative s.aperture D η gradient X).det| * f X) :=
    (chartDerivative_det_continuous g s.aperture).abs.mul hf
  have intWeighted := FreeSurfacePerspectivePullbackCells.integrableOn_cover hL centers cover weighted
  have criterion := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure Horizontal) (selected_measurable g s)
    (fun X _hX => (chart_hasFDerivAt g s.aperture X).hasFDerivWithinAt)
    (chart_injOn_selected g s) (fun u => f (hit g s u))
  rw [chart_image_selected g s] at criterion
  apply criterion.mpr
  apply intWeighted.congr
  filter_upwards [ae_restrict_mem (selected_measurable g s)] with X hX
  simp only [hit_inverseChart g s hX,smul_eq_mul]

theorem integral_pullback_le {L0 : ℝ} (hL : 0 < L0)
    (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (centers : Finset Horizontal)
    (cover : FreeSurfacePerspectivePullbackCells.CellCover L0 centers
      (selected s.aperture D η s.region))
    (f : Horizontal → ℝ) (hf : Continuous f) (nonnegative : ∀ X, 0 ≤ f X) :
    (∫ u in s.region, f (hit g s u)) ≤ jPlus P upper D s.a0 *
      (∫ X in selected s.aperture D η s.region, f X) := by
  rw [integral_pullback_identity]
  have weighted : Continuous (fun X => |(chartDerivative s.aperture D η gradient X).det| * f X) :=
    (chartDerivative_det_continuous g s.aperture).abs.mul hf
  have intW := FreeSurfacePerspectivePullbackCells.integrableOn_cover hL centers cover weighted
  have intF := FreeSurfacePerspectivePullbackCells.integrableOn_cover hL centers cover hf
  calc
    _ ≤ ∫ X in selected s.aperture D η s.region, jPlus P upper D s.a0 * f X := by
      apply setIntegral_mono_on intW (intF.const_mul _) (selected_measurable g s)
      intro X hX
      have bounds := selected_jacobian_bounds g s hX
      exact mul_le_mul_of_nonneg_right (by simpa only [abs_of_pos bounds.1] using bounds.2)
        (nonnegative X)
    _ = _ := integral_const_mul _ _

/-- Finite physical-cell multiplicity for the actual perspective hit. The
sensor integral uses its original Lebesgue mass; neither side divides by it. -/
theorem periodic_pullback_le {L0 : ℝ} (hL : 0 < L0)
    (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (centers : Finset Horizontal)
    (cover : FreeSurfacePerspectivePullbackCells.CellCover L0 centers
      (selected s.aperture D η s.region))
    (f : Horizontal → ℝ) (hf : Continuous f) (nonnegative : ∀ X, 0 ≤ f X)
    (periodic : PeriodicPhysical L0 f) :
    (∫ u in s.region, f (hit g s u)) ≤
      jPlus P upper D s.a0 * (centers.card:ℝ) * fundamentalArea L0 *
      (∫ x, f (physicalPoint L0 x) ∂TractionCapStationaryMoments.area) := by
  have cells := FreeSurfacePerspectivePullbackCells.integral_cover_le_normalized hL centers
    (selected_measurable g s) cover f hf nonnegative periodic
  have combined := (integral_pullback_le hL g s centers cover f hf nonnegative).trans
    (mul_le_mul_of_nonneg_left cells (jPlus_pos g s.a0).le)
  simpa only [mul_assoc] using combined

theorem squared_norm_pullback_le {E : Type*} [NormedAddCommGroup E]
    {L0 : ℝ} (hL : 0 < L0)
    (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (centers : Finset Horizontal)
    (cover : FreeSurfacePerspectivePullbackCells.CellCover L0 centers
      (selected s.aperture D η s.region))
    (q : Horizontal → E) (hq : Continuous q)
    (periodic : PeriodicPhysical L0 (fun X => ‖q X‖^2)) :
    (∫ u in s.region, ‖q (hit g s u)‖^2) ≤
      jPlus P upper D s.a0 * (centers.card:ℝ) * fundamentalArea L0 *
      (∫ x, ‖q (physicalPoint L0 x)‖^2 ∂TractionCapStationaryMoments.area) :=
  periodic_pullback_le hL g s centers cover (fun X => ‖q X‖^2) (hq.norm.pow 2)
    (fun _ => sq_nonneg _) periodic

theorem l2_pullback_le {E : Type*} [NormedAddCommGroup E]
    {L0 : ℝ} (hL : 0 < L0)
    (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (centers : Finset Horizontal)
    (cover : FreeSurfacePerspectivePullbackCells.CellCover L0 centers
      (selected s.aperture D η s.region))
    (q : Horizontal → E) (hq : Continuous q)
    (periodic : PeriodicPhysical L0 (fun X => ‖q X‖^2)) :
    Real.sqrt (∫ u in s.region, ‖q (hit g s u)‖^2) ≤
      Real.sqrt (fundamentalArea L0 * (centers.card:ℝ) * jPlus P upper D s.a0) *
      Real.sqrt (∫ x, ‖q (physicalPoint L0 x)‖^2 ∂TractionCapStationaryMoments.area) := by
  have bound := Real.sqrt_le_sqrt (squared_norm_pullback_le hL g s centers cover q hq periodic)
  have order : jPlus P upper D s.a0 * (centers.card:ℝ) * fundamentalArea L0 =
      fundamentalArea L0 * (centers.card:ℝ) * jPlus P upper D s.a0 := by ring
  have factor : 0 ≤ fundamentalArea L0 * (centers.card:ℝ) * jPlus P upper D s.a0 :=
    mul_nonneg (mul_nonneg (fundamentalArea_pos hL).le (Nat.cast_nonneg _)) (jPlus_pos g s.a0).le
  rw [order,Real.sqrt_mul factor] at bound
  exact bound

end
end Navier.Semantics.FreeSurfacePerspectivePullback

/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.GraphData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.GraphData
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.SensorRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.SensorRegion
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.inverseChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.inverseChart
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chartDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chartDerivative
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.selected
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.jPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.jPlus
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.sensorCamera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.sensorCamera
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.graph_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.graph_lipschitz
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.cameraAdmission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.cameraAdmission
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.hit
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.gap_pos
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.inverseChart_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.inverseChart_continuous
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.selected_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.selected_measurable
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chart_ray_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chart_ray_identity
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.inverseChart_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.inverseChart_hit
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.hit_inverseChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.hit_inverseChart
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chart_injOn_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chart_injOn_selected
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chart_image_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chart_image_selected
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chart_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chart_hasFDerivAt
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chartDerivative_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chartDerivative_det
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.selected_ray_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.selected_ray_bound
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.selected_dot_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.selected_dot_bound
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.selected_jacobian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.selected_jacobian_bounds
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chart_measurableEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chart_measurableEmbedding
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.hit_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.hit_measurable
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.lintegral_pullback_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.lintegral_pullback_identity
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.lintegral_pullback_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.lintegral_pullback_le
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.integral_pullback_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.integral_pullback_identity
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.hit_image_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.hit_image_region
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.jPlus_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.jPlus_pos
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.chartDerivative_det_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.chartDerivative_det_continuous
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.integrableOn_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.integrableOn_pullback
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.integral_pullback_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.integral_pullback_le
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.periodic_pullback_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.periodic_pullback_le
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.squared_norm_pullback_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.squared_norm_pullback_le
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullback.l2_pullback_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullback.l2_pullback_le
