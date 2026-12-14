import Navier.Semantics.FreeSurfacePerspectivePullback
import Navier.Semantics.FreeSurfacePerspectiveRadialSweepAlgebra
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! Fixed-parameter radial interpolation of two actual perspective hits.
The graphs share their global bounds and sensor labels. Derivatives are taken
within the original measurable sensor region, including its boundary. -/

namespace Navier.Semantics.FreeSurfacePerspectiveRadialSweep

open Set Filter MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera
  FreeSurfacePerspectivePullback
open scoped NNReal ENNReal BigOperators RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {η η₀ η₁ : Horizontal → ℝ} {gradient gradient₀ gradient₁ : Horizontal → Horizontal}
  {P : ℝ≥0} {lower upper D : ℝ}

/-- Positive radial scale of the actual hit, with no extra sensor mass. -/
def rayFactor (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) : ℝ := 1 - η (hit g s u) / D

theorem rayFactor_bounds (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) :
    0 < 1-upper/D ∧ 1-upper/D ≤ rayFactor g s u ∧ rayFactor g s u ≤ 1-lower/D := by
  have hd := g.camera_pos
  have above := div_le_div_of_nonneg_right (g.upper_bound (hit g s u)) hd.le
  have below := div_le_div_of_nonneg_right (g.lower_bound (hit g s u)) hd.le
  have camera : upper / D < 1 := (div_lt_one hd).mpr g.below_camera
  dsimp only [rayFactor]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem rayFactor_pos (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) : 0 < rayFactor g s u :=
  (rayFactor_bounds g s u).1.trans_le (rayFactor_bounds g s u).2.1

theorem hit_ray (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u : Horizontal} (hu : u ∈ s.region) :
    hit g s u = s.aperture + rayFactor g s u • (u-s.aperture) := by
  let admission := cameraAdmission g s u hu
  have root := sub_eq_zero.mp (primaryHeight_spec admission).2
  have actual : hit g s u = rayHorizontal (sensorCamera g s u) (primaryHeight admission) := by
    simp only [hit, dif_pos hu, primaryPoint, horizontal_lift]
  unfold rayFactor
  rw [actual, ← root, rayHorizontal_physical]
  rfl

theorem rayFactor_sub (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u v : Horizontal) :
    |rayFactor g s u-rayFactor g s v| = |η (hit g s u)-η (hit g s v)|/D := by
  have equal : rayFactor g s u-rayFactor g s v =
      -(η (hit g s u)-η (hit g s v))/D := by unfold rayFactor; ring
  rw [equal, abs_div, abs_neg, abs_of_pos g.camera_pos]

/-- A global comparison between existing labels; no segment in the sensor set is assumed. -/
theorem hit_distance_bound (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u v : Horizontal} (hu : u ∈ s.region) (hv : v ∈ s.region) :
    ‖hit g s u-hit g s v‖ ≤
      ((1-lower/D)/(1-(s.a0:ℝ)*(P:ℝ)))*‖u-v‖ := by
  have positive : 0 < 1-(s.a0:ℝ)*(P:ℝ) := sub_pos.mpr s.contraction
  have difference : hit g s u-hit g s v =
      rayFactor g s u • (u-v) +
        (rayFactor g s u-rayFactor g s v) • (v-s.aperture) := by
    rw [hit_ray g s hu, hit_ray g s hv]
    module
  have triangle := norm_add_le (rayFactor g s u • (u-v))
    ((rayFactor g s u-rayFactor g s v) • (v-s.aperture))
  rw [← difference, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (rayFactor_pos g s u), rayFactor_sub] at triangle
  have lip := (graph_lipschitz g).dist_le_mul (hit g s u) (hit g s v)
  rw [Real.dist_eq, dist_eq_norm] at lip
  have second := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right lip g.camera_pos.le) (norm_nonneg (v-s.aperture))
  have coefficient := mul_le_mul_of_nonneg_right (s.look v hv)
    (mul_nonneg P.coe_nonneg (norm_nonneg (hit g s u-hit g s v)))
  have rearrange : (P:ℝ)*‖hit g s u-hit g s v‖/D*‖v-s.aperture‖ =
      (‖v-s.aperture‖/D)*((P:ℝ)*‖hit g s u-hit g s v‖) := by ring
  rw [rearrange] at second
  have first := mul_le_mul_of_nonneg_right (rayFactor_bounds g s u).2.2 (norm_nonneg (u-v))
  have bound : (1-(s.a0:ℝ)*(P:ℝ))*‖hit g s u-hit g s v‖ ≤ (1-lower/D)*‖u-v‖ := by
    nlinarith
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ positive).mpr (by nlinarith)

theorem hit_continuousOn (g : GraphData η gradient P lower upper D) (s : SensorRegion P D) :
    ContinuousOn (hit g s) s.region := by
  have numerator : 0 < 1-lower/D :=
    (rayFactor_bounds g s s.aperture).1.trans_le (by
      have order := div_le_div_of_nonneg_right g.ordered g.camera_pos.le
      linarith)
  let K : ℝ≥0 := ⟨(1-lower/D)/(1-(s.a0:ℝ)*(P:ℝ)),
    (div_pos numerator (sub_pos.mpr s.contraction)).le⟩
  apply (LipschitzOnWith.of_dist_le_mul (K := K) ?_).continuousOn
  intro u hu v hv
  simp only [dist_eq_norm]
  have coeK : (K:ℝ) = (1-lower/D)/(1-(s.a0:ℝ)*(P:ℝ)) := rfl
  rw [coeK]
  exact hit_distance_bound g s hu hv

def rayDot (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) : ℝ := inner ℝ (gradient (hit g s u)) (D⁻¹ • (u-s.aperture))

theorem rayDot_bound (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u : Horizontal} (hu : u ∈ s.region) : |rayDot g s u| ≤ (s.a0:ℝ)*(P:ℝ) := by
  have cauchy := abs_real_inner_le_norm (gradient (hit g s u)) (D⁻¹ • (u-s.aperture))
  have look : ‖D⁻¹ • (u-s.aperture)‖ ≤ (s.a0:ℝ) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr g.camera_pos),
      ← div_eq_inv_mul] using s.look u hu
  exact cauchy.trans (by
    simpa only [mul_comm] using mul_le_mul (g.slope (hit g s u)) look
      (norm_nonneg _) P.coe_nonneg)

theorem rayDot_gap (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u : Horizontal} (hu : u ∈ s.region) : 0 < 1+rayDot g s u := by
  have bound := (abs_le.mp (rayDot_bound g s hu)).1
  linarith [s.contraction]

def hitDerivative (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (u : Horizontal) : Horizontal →L[ℝ] Horizontal :=
  rayFactor g s u • ContinuousLinearMap.id ℝ Horizontal -
    (rayFactor g s u/(1+rayDot g s u)) •
      (innerSL ℝ (gradient (hit g s u))).smulRight (D⁻¹ • (u-s.aperture))

theorem chartDerivative_radial (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u : Horizontal} (hu : u ∈ s.region) :
    chartDerivative s.aperture D η gradient (hit g s u) =
      (rayFactor g s u)⁻¹ • (ContinuousLinearMap.id ℝ Horizontal +
        (innerSL ℝ (gradient (hit g s u))).smulRight (D⁻¹ • (u-s.aperture))) := by
  have position : hit g s u-s.aperture = rayFactor g s u • (u-s.aperture) := by
    rw [hit_ray g s hu]
    module
  have gap : D-η (hit g s u) = D*rayFactor g s u := by
    unfold rayFactor
    field_simp [g.camera_pos.ne']
  ext1 v
  simp only [chartDerivative, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    position, gap]
  match_scalars <;> try field_simp [(rayFactor_pos g s u).ne', g.camera_pos.ne']

theorem hitDerivative_leftInverse (g : GraphData η gradient P lower upper D)
    (s : SensorRegion P D) {u : Horizontal} (hu : u ∈ s.region) :
    Function.LeftInverse (hitDerivative g s u)
      (chartDerivative s.aperture D η gradient (hit g s u)) := by
  intro v
  rw [chartDerivative_radial g s hu]
  let t := rayFactor g s u
  let a := D⁻¹ • (u-s.aperture)
  let q := gradient (hit g s u)
  have ht : t ≠ 0 := (rayFactor_pos g s u).ne'
  have hc : 1+inner ℝ q a ≠ 0 := (rayDot_gap g s hu).ne'
  change t • (t⁻¹ • (v+inner ℝ q v • a)) -
    (t/(1+inner ℝ q a)) • (inner ℝ q (t⁻¹ • (v+inner ℝ q v • a))) • a = v
  simp only [inner_smul_right, inner_add_right]
  match_scalars <;> field_simp [ht, hc] <;> ring

/-- The total hit is zero off the sensor. Its actual inverse identity and
within continuity justify this derivative without differentiating that extension. -/
theorem hit_hasFDerivWithinAt (g : GraphData η gradient P lower upper D)
    (s : SensorRegion P D) {u : Horizontal} (hu : u ∈ s.region) :
    HasFDerivWithinAt (hit g s) (hitDerivative g s u) s.region u := by
  have composition : inverseChart s.aperture D η ∘ hit g s =ᶠ[𝓝[s.region] u] id := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact inverseChart_hit g s hv
  have result := HasFDerivWithinAt.of_comp_of_leftInverse
    (t := Set.univ) ((hit_continuousOn g s u hu).tendsto.mono_right (by simp))
    (chart_hasFDerivAt g s.aperture (hit g s u)).hasFDerivWithinAt
    (hasFDerivWithinAt_id u s.region) composition (hitDerivative_leftInverse g s hu) hu
  simpa only [ContinuousLinearMap.comp_id] using result

def sweep (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (τ : ℝ) (u : Horizontal) : Horizontal :=
  (1-τ) • hit g₀ s u + τ • hit g₁ s u

def sweepFactor (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (τ : ℝ) (u : Horizontal) : ℝ :=
  (1-τ)*rayFactor g₀ s u + τ*rayFactor g₁ s u

def sweepDerivative (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (τ : ℝ) (u : Horizontal) : Horizontal →L[ℝ] Horizontal :=
  (1-τ) • hitDerivative g₀ s u + τ • hitDerivative g₁ s u

theorem sweep_hasFDerivWithinAt (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (τ : ℝ) {u : Horizontal} (hu : u ∈ s.region) :
    HasFDerivWithinAt (sweep g₀ g₁ s τ) (sweepDerivative g₀ g₁ s τ u) s.region u :=
  ((hit_hasFDerivWithinAt g₀ s hu).const_smul (1-τ)).add
    ((hit_hasFDerivWithinAt g₁ s hu).const_smul τ)

/-- Strict order between two admitted labels on a common positive ray. The
global graph Lipschitz bound compares their hits even across sensor gaps. -/
theorem radial_order (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u v : Horizontal} (hu : u ∈ s.region) (hv : v ∈ s.region)
    {c : ℝ} (hc : 1 < c) (ray : v-s.aperture = c • (u-s.aperture)) :
    rayFactor g s u < c*rayFactor g s v := by
  by_contra not_ordered
  have nonnegative : 0 ≤ rayFactor g s u-c*rayFactor g s v := by
    linarith [le_of_not_gt not_ordered]
  have difference : hit g s v-hit g s u =
      (c*rayFactor g s v-rayFactor g s u) • (u-s.aperture) := by
    rw [hit_ray g s hv, hit_ray g s hu]
    rw [ray]
    module
  have lip := (graph_lipschitz g).dist_le_mul (hit g s v) (hit g s u)
  rw [Real.dist_eq, dist_eq_norm, difference, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : c*rayFactor g s v-rayFactor g s u ≤ 0)] at lip
  have equation : η (hit g s v)-η (hit g s u) =
      D*(rayFactor g s u-rayFactor g s v) := by
    unfold rayFactor
    field_simp [g.camera_pos.ne']
    ring
  have signed : D*(rayFactor g s u-rayFactor g s v) ≤
      |η (hit g s v)-η (hit g s u)| := by
    rw [← equation]
    exact le_abs_self _
  have look : ‖u-s.aperture‖ ≤ (s.a0:ℝ)*D :=
    (div_le_iff₀ g.camera_pos).mp (s.look u hu)
  have cap := mul_le_mul_of_nonneg_left look (mul_nonneg P.coe_nonneg nonnegative)
  have lifted : D*(rayFactor g s u-rayFactor g s v) ≤
      D*((s.a0:ℝ)*(P:ℝ)*(rayFactor g s u-c*rayFactor g s v)) := by
    calc
      _ ≤ (P:ℝ)*(-(c*rayFactor g s v-rayFactor g s u)*‖u-s.aperture‖) := signed.trans lip
      _ = (P:ℝ)*(rayFactor g s u-c*rayFactor g s v)*‖u-s.aperture‖ := by ring
      _ ≤ (P:ℝ)*(rayFactor g s u-c*rayFactor g s v)*((s.a0:ℝ)*D) := cap
      _ = _ := by ring
  have reduced := (mul_le_mul_iff_right₀ g.camera_pos).mp lifted
  have smaller := mul_le_mul_of_nonneg_right s.contraction.le nonnegative
  have strict := mul_pos (sub_pos.mpr hc) (rayFactor_pos g s v)
  nlinarith

theorem sweepFactor_bounds (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (u : Horizontal) :
    1-upper/D ≤ sweepFactor g₀ g₁ s τ u ∧ sweepFactor g₀ g₁ s τ u ≤ 1-lower/D := by
  have b₀ := rayFactor_bounds g₀ s u
  have b₁ := rayFactor_bounds g₁ s u
  have w₀ := sub_nonneg.mpr hτ.2
  dsimp only [sweepFactor]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left b₀.2.1 w₀,
      mul_le_mul_of_nonneg_left b₁.2.1 hτ.1]
  · nlinarith [mul_le_mul_of_nonneg_left b₀.2.2 w₀,
      mul_le_mul_of_nonneg_left b₁.2.2 hτ.1]

theorem sweepFactor_pos (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (u : Horizontal) :
    0 < sweepFactor g₀ g₁ s τ u :=
  (rayFactor_bounds g₀ s u).1.trans_le (sweepFactor_bounds g₀ g₁ s hτ u).1

theorem sweep_ray (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (τ : ℝ) {u : Horizontal} (hu : u ∈ s.region) :
    sweep g₀ g₁ s τ u = s.aperture+sweepFactor g₀ g₁ s τ u • (u-s.aperture) := by
  unfold sweep sweepFactor
  rw [hit_ray g₀ s hu, hit_ray g₁ s hu]
  module

theorem sweep_radial_order (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) {u v : Horizontal}
    (hu : u ∈ s.region) (hv : v ∈ s.region)
    {c : ℝ} (hc : 1 < c) (ray : v-s.aperture = c • (u-s.aperture)) :
    sweepFactor g₀ g₁ s τ u < c*sweepFactor g₀ g₁ s τ v := by
  have first := radial_order g₀ s hu hv hc ray
  have second := radial_order g₁ s hu hv hc ray
  rcases lt_or_eq_of_le hτ.2 with before | endpoint
  · have strict := mul_lt_mul_of_pos_left first (sub_pos.mpr before)
    have weak := mul_le_mul_of_nonneg_left second.le hτ.1
    dsimp only [sweepFactor]
    nlinarith
  · subst τ
    simpa only [sweepFactor, sub_self, zero_mul, one_mul, zero_add] using second

theorem sweep_injOn (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) : InjOn (sweep g₀ g₁ s τ) s.region := by
  intro u hu v hv same
  have tu := sweepFactor_pos g₀ g₁ s hτ u
  have tv := sweepFactor_pos g₀ g₁ s hτ v
  have aligned : sweepFactor g₀ g₁ s τ u • (u-s.aperture) =
      sweepFactor g₀ g₁ s τ v • (v-s.aperture) := by
    rw [sweep_ray g₀ g₁ s τ hu, sweep_ray g₀ g₁ s τ hv] at same
    exact add_left_cancel same
  have direction : u-s.aperture =
      (sweepFactor g₀ g₁ s τ v/sweepFactor g₀ g₁ s τ u) • (v-s.aperture) := by
    calc
      u-s.aperture = (sweepFactor g₀ g₁ s τ u)⁻¹ •
          (sweepFactor g₀ g₁ s τ u • (u-s.aperture)) := by
        rw [smul_smul, inv_mul_cancel₀ tu.ne', one_smul]
      _ = _ := by rw [aligned, smul_smul]; congr 1; ring
  have reverse : v-s.aperture =
      (sweepFactor g₀ g₁ s τ u/sweepFactor g₀ g₁ s τ v) • (u-s.aperture) := by
    calc
      v-s.aperture = (sweepFactor g₀ g₁ s τ v)⁻¹ •
          (sweepFactor g₀ g₁ s τ v • (v-s.aperture)) := by
        rw [smul_smul, inv_mul_cancel₀ tv.ne', one_smul]
      _ = _ := by rw [← aligned, smul_smul]; congr 1; ring
  have equal_factor : sweepFactor g₀ g₁ s τ u = sweepFactor g₀ g₁ s τ v := by
    rcases lt_trichotomy (sweepFactor g₀ g₁ s τ u) (sweepFactor g₀ g₁ s τ v) with lt | eq | gt
    · have larger : 1 < sweepFactor g₀ g₁ s τ v/sweepFactor g₀ g₁ s τ u :=
        (one_lt_div tu).mpr lt
      have impossible := sweep_radial_order g₀ g₁ s hτ hv hu larger direction
      rw [div_mul_cancel₀ _ tu.ne'] at impossible
      exact (lt_irrefl _ impossible).elim
    · exact eq
    · have larger : 1 < sweepFactor g₀ g₁ s τ u/sweepFactor g₀ g₁ s τ v :=
        (one_lt_div tv).mpr gt
      have impossible := sweep_radial_order g₀ g₁ s hτ hu hv larger reverse
      rw [div_mul_cancel₀ _ tv.ne'] at impossible
      exact (lt_irrefl _ impossible).elim
  rw [equal_factor] at direction
  rw [div_self tv.ne', one_smul] at direction
  simpa only [sub_add_cancel] using congrArg (fun X : Horizontal => X+s.aperture) direction

theorem sweepDerivative_det (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (τ : ℝ) {u : Horizontal} (hu : u ∈ s.region) :
    (sweepDerivative g₀ g₁ s τ u).det = sweepFactor g₀ g₁ s τ u *
      ((1-τ)*rayFactor g₀ s u/(1+rayDot g₀ s u) +
        τ*rayFactor g₁ s u/(1+rayDot g₁ s u)) :=
  FreeSurfacePerspectiveRadialSweepAlgebra.weightedRadialDerivative_det τ
    (rayFactor g₀ s u) (rayFactor g₁ s u) (D⁻¹ • (u-s.aperture))
    (gradient₀ (hit g₀ s u)) (gradient₁ (hit g₁ s u))
    (rayDot_gap g₀ s hu).ne' (rayDot_gap g₁ s hu).ne'

/-- The same `jPlus` as the endpoint pullback controls the entire fixed sweep. -/
theorem sweep_det_bound (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) {u : Horizontal} (hu : u ∈ s.region) :
    0 < (sweepDerivative g₀ g₁ s τ u).det ∧
      1 ≤ jPlus P upper D s.a0 * (sweepDerivative g₀ g₁ s τ u).det := by
  have bounds := FreeSurfacePerspectiveRadialSweepAlgebra.weightedRadialDerivative_det_bounds
    τ (rayFactor g₀ s u) (rayFactor g₁ s u) (1-upper/D) ((s.a0:ℝ)*(P:ℝ))
    (D⁻¹ • (u-s.aperture)) (gradient₀ (hit g₀ s u)) (gradient₁ (hit g₁ s u))
    (rayFactor_bounds g₀ s u).1 (rayFactor_bounds g₀ s u).2.1
    (rayFactor_bounds g₁ s u).2.1 hτ.1 hτ.2
    (mul_nonneg s.a0.coe_nonneg P.coe_nonneg) s.contraction
    (rayDot_bound g₀ s hu) (rayDot_bound g₁ s hu)
  change 0 < (sweepDerivative g₀ g₁ s τ u).det ∧
    (1-upper/D)^2 ≤ (1+(s.a0:ℝ)*(P:ℝ))*(sweepDerivative g₀ g₁ s τ u).det at bounds
  have identity : jPlus P upper D s.a0 * (1-upper/D)^2 = 1+(s.a0:ℝ)*(P:ℝ) := by
    unfold jPlus
    field_simp [g₀.camera_pos.ne', (sub_pos.mpr g₀.below_camera).ne']
  have factor_pos : 0 < 1+(s.a0:ℝ)*(P:ℝ) := by positivity
  refine ⟨bounds.1, (mul_le_mul_iff_right₀ factor_pos).mp ?_⟩
  simp only [mul_one]
  calc
    1+(s.a0:ℝ)*(P:ℝ) = jPlus P upper D s.a0 * (1-upper/D)^2 := identity.symm
    _ ≤ jPlus P upper D s.a0 *
        ((1+(s.a0:ℝ)*(P:ℝ))*(sweepDerivative g₀ g₁ s τ u).det) :=
      mul_le_mul_of_nonneg_left bounds.2 (jPlus_pos g₀ s.a0).le
    _ = (1+(s.a0:ℝ)*(P:ℝ)) *
        (jPlus P upper D s.a0 * (sweepDerivative g₀ g₁ s τ u).det) := by ring

theorem sweep_measurable (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D) (τ : ℝ) :
    Measurable (sweep g₀ g₁ s τ) :=
  ((hit_measurable g₀ s).const_smul (1-τ)).add ((hit_measurable g₁ s).const_smul τ)

theorem sweep_image_measurable (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) : MeasurableSet (sweep g₀ g₁ s τ '' s.region) :=
  measurable_image_of_fderivWithin s.measurable
    (fun _ hu => sweep_hasFDerivWithinAt g₀ g₁ s τ hu) (sweep_injOn g₀ g₁ s hτ)

theorem lintegral_sweep_identity (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (q : Horizontal → ℝ≥0∞) :
    (∫⁻ X in sweep g₀ g₁ s τ '' s.region, q X) =
      ∫⁻ u in s.region, ENNReal.ofReal |(sweepDerivative g₀ g₁ s τ u).det| *
        q (sweep g₀ g₁ s τ u) :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Horizontal)
    s.measurable (fun _ hu => sweep_hasFDerivWithinAt g₀ g₁ s τ hu)
    (sweep_injOn g₀ g₁ s hτ) q

/-- Physical-area domination on the actual swept image. No density, injectivity,
Jacobian or image-coverage certificate is supplied as a premise. -/
theorem lintegral_sweep_le (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (q : Horizontal → ℝ≥0∞) :
    (∫⁻ u in s.region, q (sweep g₀ g₁ s τ u)) ≤
      ENNReal.ofReal (jPlus P upper D s.a0) *
        ∫⁻ X in sweep g₀ g₁ s τ '' s.region, q X := by
  rw [lintegral_sweep_identity g₀ g₁ s hτ]
  calc
    _ ≤ ∫⁻ u in s.region, ENNReal.ofReal (jPlus P upper D s.a0) *
        (ENNReal.ofReal |(sweepDerivative g₀ g₁ s τ u).det| * q (sweep g₀ g₁ s τ u)) := by
      apply setLIntegral_mono' s.measurable
      intro u hu
      have bounds := sweep_det_bound g₀ g₁ s hτ hu
      have factor : 1 ≤ ENNReal.ofReal (jPlus P upper D s.a0) *
          ENNReal.ofReal |(sweepDerivative g₀ g₁ s τ u).det| := by
        rw [← ENNReal.ofReal_mul (jPlus_pos g₀ s.a0).le]
        simpa only [ENNReal.ofReal_one, abs_of_pos bounds.1] using
          ENNReal.ofReal_le_ofReal bounds.2
      calc
        q (sweep g₀ g₁ s τ u) = 1*q (sweep g₀ g₁ s τ u) := by simp
        _ ≤ (ENNReal.ofReal (jPlus P upper D s.a0) *
            ENNReal.ofReal |(sweepDerivative g₀ g₁ s τ u).det|) *
            q (sweep g₀ g₁ s τ u) := mul_le_mul_left factor _
        _ = _ := mul_assoc _ _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end
end Navier.Semantics.FreeSurfacePerspectiveRadialSweep
