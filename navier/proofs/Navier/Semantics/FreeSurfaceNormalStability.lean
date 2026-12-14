import Navier.Semantics.FreeSurfacePerspectiveLocalError
import Navier.Semantics.FreeSurfaceOpticalConeScene
import Navier.Semantics.FreeSurfaceVisibilityCoverage

/-! Euclidean graph-normal stability at distinct primary hits, followed by a
bounded direct-reflection comparison on the original acquisition measure. -/

namespace Navier.Semantics.FreeSurfaceNormalStability

open Set MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera
  FreeSurfacePerspectiveLocalError FreeSurfaceOpticalConeScene
  FreeSurfaceWeightedObservationMeasure
open scoped NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem normal_radial_identity (p q : Horizontal) :
    ‖p-q‖^2 = (jacobian p-jacobian q)^2 +
      jacobian p*jacobian q*‖unitNormal p-unitNormal q‖^2 := by
  have jp := (jacobian_pos p).ne'
  have jq := (jacobian_pos q).ne'
  have pair : jacobian p*jacobian q * inner ℝ (unitNormal p) (unitNormal q) =
      1+inner ℝ p q := by
    simp only [unitNormal,real_inner_smul_left,inner_smul_right,normal_inner]
    field_simp [jp,jq]
  have ps := radiusJacobian_sq ‖p‖
  have qs := radiusJacobian_sq ‖q‖
  change (jacobian p)^2 = 1+‖p‖^2 at ps
  change (jacobian q)^2 = 1+‖q‖^2 at qs
  rw [norm_sub_sq_real,norm_sub_sq_real,unitNormal_norm,unitNormal_norm]
  nlinarith

/-- Both spaces carry their existing Euclidean norms. Normal error is chordal. -/
theorem unitNormal_sub_le (p q : Horizontal) :
    ‖unitNormal p-unitNormal q‖ ≤ ‖p-q‖ := by
  have identity := normal_radial_identity p q
  have jp : 1 ≤ jacobian p := one_le_radiusJacobian ‖p‖
  have jq : 1 ≤ jacobian q := one_le_radiusJacobian ‖q‖
  have product : 1 ≤ jacobian p*jacobian q := by nlinarith
  have square := sq_nonneg ‖unitNormal p-unitNormal q‖
  have scaled := mul_nonneg (sub_nonneg.mpr product) square
  nlinarith [sq_nonneg (jacobian p-jacobian q),norm_nonneg (p-q),
    norm_nonneg (unitNormal p-unitNormal q)]

theorem unitNormal_lipschitz : LipschitzWith 1 unitNormal := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using unitNormal_sub_le p q

theorem unitNormal_sub_le_two (p q : Horizontal) :
    ‖unitNormal p-unitNormal q‖ ≤ 2 := by
  calc
    _ ≤ ‖unitNormal p‖+‖unitNormal q‖ := norm_sub_le _ _
    _ = 2 := by rw [unitNormal_norm,unitNormal_norm]; norm_num

def normalAllowance (a : ℝ) (P : ℝ≥0) (h p : ℝ) (H : ℝ≥0) : ℝ :=
  min 2 (p+(H:ℝ)*a*h/(1-a*(P:ℝ)))

def pointAllowance (a : ℝ) (P : ℝ≥0) (h : ℝ) : ℝ :=
  Real.sqrt (1+a^2)*h/(1-a*(P:ℝ))

/-- The slope discrepancy is sampled at the actual hit. Candidate slope
regularity transports its value to the candidate's distinct hit. -/
theorem normal_at_actual_bound {c : Camera} {η ζ : Horizontal → ℝ}
    {Pη Pζ H : ℝ≥0} {lη uη aη lζ uζ aζ h p : ℝ}
    (gη : GraphAdmission c η Pη lη uη aη)
    (gζ : GraphAdmission c ζ Pζ lζ uζ aζ)
    (gradientη gradientζ : Horizontal → Horizontal)
    (regular : LipschitzWith H gradientζ)
    (height : |η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη))| ≤ h)
    (slope : ‖gradientη (horizontal (primaryPoint gη))-
      gradientζ (horizontal (primaryPoint gη))‖ ≤ p) :
    ‖unitNormal (gradientη (horizontal (primaryPoint gη)))-
      unitNormal (gradientζ (horizontal (primaryPoint gζ)))‖ ≤
        normalAllowance aζ Pζ h p H := by
  have displacement := primary_horizontal_displacement_at_actual gη gζ
  have denominator := sub_pos.mpr gζ.contraction
  have hbound : ‖horizontal (primaryPoint gη)-horizontal (primaryPoint gζ)‖ ≤
      aζ*h/(1-aζ*(Pζ:ℝ)) := by
    exact displacement.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left height gζ.a0_nonneg) denominator.le)
  have moved := regular.norm_sub_le (horizontal (primaryPoint gη))
    (horizontal (primaryPoint gζ))
  have triangle := norm_sub_le_norm_sub_add_norm_sub
    (gradientη (horizontal (primaryPoint gη)))
    (gradientζ (horizontal (primaryPoint gη)))
    (gradientζ (horizontal (primaryPoint gζ)))
  have total : ‖gradientη (horizontal (primaryPoint gη))-
      gradientζ (horizontal (primaryPoint gζ))‖ ≤
        p+(H:ℝ)*aζ*h/(1-aζ*(Pζ:ℝ)) := by
    have shifted := moved.trans (mul_le_mul_of_nonneg_left hbound H.coe_nonneg)
    calc
      _ ≤ p+(H:ℝ)*(aζ*h/(1-aζ*(Pζ:ℝ))) := triangle.trans (add_le_add slope shifted)
      _ = _ := by ring
  exact le_min (unitNormal_sub_le_two _ _) ((unitNormal_sub_le _ _).trans total)

/-- Swapping the roles changes both the sampled discrepancy and its conditioning. -/
theorem normal_at_candidate_bound {c : Camera} {η ζ : Horizontal → ℝ}
    {Pη Pζ H : ℝ≥0} {lη uη aη lζ uζ aζ h p : ℝ}
    (gη : GraphAdmission c η Pη lη uη aη)
    (gζ : GraphAdmission c ζ Pζ lζ uζ aζ)
    (gradientη gradientζ : Horizontal → Horizontal)
    (regular : LipschitzWith H gradientη)
    (height : |η (horizontal (primaryPoint gζ))-ζ (horizontal (primaryPoint gζ))| ≤ h)
    (slope : ‖gradientη (horizontal (primaryPoint gζ))-
      gradientζ (horizontal (primaryPoint gζ))‖ ≤ p) :
    ‖unitNormal (gradientη (horizontal (primaryPoint gη)))-
      unitNormal (gradientζ (horizontal (primaryPoint gζ)))‖ ≤
        normalAllowance aη Pη h p H := by
  have swapped := normal_at_actual_bound gζ gη gradientζ gradientη regular
    (by simpa only [abs_sub_comm] using height) (by simpa only [norm_sub_rev] using slope)
  simpa only [norm_sub_rev] using swapped

/-- The incident direction is the existing proved unit camera view. -/
theorem reflected_sub_le (c : Camera) (p q : Horizontal) :
    ‖reflected c p-reflected c q‖ ≤ 2*‖unitNormal p-unitNormal q‖ := by
  let n := unitNormal p
  let m := unitNormal q
  let v := view c
  let a := inner ℝ n v
  let b := inner ℝ m v
  let t := inner ℝ n m
  have hn : ‖n‖ = 1 := unitNormal_norm p
  have hm : ‖m‖ = 1 := unitNormal_norm q
  have hv : ‖v‖ = 1 := view_norm c
  have mm : inner ℝ m m = 1 := by rw [real_inner_self_eq_norm_sq,hm]; norm_num
  have nx : ‖n-t • m‖^2 = 1-t^2 := by
    rw [norm_sub_sq_real,norm_smul,inner_smul_right,hn,hm]
    simp only [Real.norm_eq_abs,sq_abs,one_pow,mul_one]
    dsimp [t]
    ring
  have vy : ‖v-b • m‖^2 = 1-b^2 := by
    have sym : inner ℝ v m = inner ℝ m v := real_inner_comm _ _
    rw [norm_sub_sq_real,norm_smul,inner_smul_right,hv,hm,sym]
    simp only [Real.norm_eq_abs,sq_abs,one_pow,mul_one]
    dsimp [b]
    ring
  have xy : inner ℝ (n-t • m) (v-b • m) = a-t*b := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_smul_right,mm]
    dsimp [a,b,t]
    ring
  have cs := pow_le_pow_left₀ (abs_nonneg (inner ℝ (n-t • m) (v-b • m)))
    (abs_real_inner_le_norm (n-t • m) (v-b • m)) 2
  rw [sq_abs,mul_pow,nx,vy,xy] at cs
  have gram : a^2+b^2-2*a*b*t ≤ 1-t^2 := by nlinarith [cs]
  have chord : ‖n-m‖^2 = 2-2*t := by
    rw [norm_sub_sq_real,hn,hm]
    dsimp [t]
    ring
  have reflectedSquare : ‖reflected c p-reflected c q‖^2 =
      4*(a^2+b^2-2*a*b*t) := by
    have expression : reflected c p-reflected c q = (2*a) • n-(2*b) • m := by
      dsimp [reflected,a,b,n,m,v]
      module
    rw [expression,norm_sub_sq_real,norm_smul,norm_smul,
      real_inner_smul_left,inner_smul_right,hn,hm]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs,mul_one]
    dsimp [t]
    ring
  have squared : ‖reflected c p-reflected c q‖^2 ≤ (2*‖n-m‖)^2 := by
    rw [reflectedSquare,mul_pow,chord]
    nlinarith [sq_nonneg (1-t)]
  change ‖reflected c p-reflected c q‖ ≤ 2*‖n-m‖
  nlinarith [norm_nonneg (reflected c p-reflected c q),norm_nonneg (n-m)]

/-- External scalar optical premises. This does not authenticate a Fresnel law
or illumination calibration. Direction differences use Euclidean chords. -/
structure ReflectionLaw where
  fresnel : ℝ → ℝ
  illumination : Cartesian → Cartesian → ℝ
  range : ℝ≥0
  fresnelGain : ℝ≥0
  positionGain : ℝ≥0
  directionGain : ℝ≥0
  fresnel_range : ∀ x, 0 ≤ fresnel x ∧ fresnel x ≤ 1
  fresnel_lipschitz : LipschitzWith fresnelGain fresnel
  illumination_range : ∀ P r, 0 ≤ illumination P r ∧ illumination P r ≤ range
  illumination_difference : ∀ P Q r s,
    |illumination P r-illumination Q s| ≤
      (positionGain:ℝ)*‖P-Q‖+(directionGain:ℝ)*‖r-s‖

def directReflection (law : ReflectionLaw) (c : Camera) (point : Cartesian)
    (slope : Horizontal) : ℝ :=
  law.fresnel (inner ℝ (unitNormal slope) (view c)) *
    law.illumination point (reflected c slope)

theorem directReflection_range (law : ReflectionLaw) (c : Camera)
    (point : Cartesian) (slope : Horizontal) :
    0 ≤ directReflection law c point slope ∧ directReflection law c point slope ≤ law.range := by
  have f := law.fresnel_range (inner ℝ (unitNormal slope) (view c))
  have l := law.illumination_range point (reflected c slope)
  constructor
  · exact mul_nonneg f.1 l.1
  · exact (mul_le_mul_of_nonneg_right f.2 l.1).trans (by simpa using l.2)

def normalGain (law : ReflectionLaw) : ℝ :=
  (law.range:ℝ)*law.fresnelGain+2*law.directionGain

theorem directReflection_difference (law : ReflectionLaw) (c : Camera)
    (P Q : Cartesian) (p q : Horizontal) :
    |directReflection law c P p-directReflection law c Q q| ≤
      (law.positionGain:ℝ)*‖P-Q‖+normalGain law*‖unitNormal p-unitNormal q‖ := by
  let fp := law.fresnel (inner ℝ (unitNormal p) (view c))
  let fq := law.fresnel (inner ℝ (unitNormal q) (view c))
  let lp := law.illumination P (reflected c p)
  let lq := law.illumination Q (reflected c q)
  have fpr : 0 ≤ fp ∧ fp ≤ 1 := law.fresnel_range _
  have lqr : 0 ≤ lq ∧ lq ≤ law.range := law.illumination_range _ _
  have incidence : |inner ℝ (unitNormal p) (view c)-inner ℝ (unitNormal q) (view c)| ≤
      ‖unitNormal p-unitNormal q‖ := by
    simpa only [inner_sub_left,view_norm,mul_one] using
      abs_real_inner_le_norm (unitNormal p-unitNormal q) (view c)
  have fbound : |fp-fq| ≤ (law.fresnelGain:ℝ)*‖unitNormal p-unitNormal q‖ := by
    have bound := law.fresnel_lipschitz.dist_le_mul
      (inner ℝ (unitNormal p) (view c)) (inner ℝ (unitNormal q) (view c))
    rw [Real.dist_eq,Real.dist_eq] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left incidence law.fresnelGain.coe_nonneg)
  have lbound := law.illumination_difference P Q (reflected c p) (reflected c q)
  have lbound' : |lp-lq| ≤ (law.positionGain:ℝ)*‖P-Q‖+
      2*(law.directionGain:ℝ)*‖unitNormal p-unitNormal q‖ := by
    have bounded := lbound.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (reflected_sub_le c p q) law.directionGain.coe_nonneg))
    simpa only [lp,lq,mul_assoc,mul_left_comm] using bounded
  have split : fp*lp-fq*lq = fp*(lp-lq)+(fp-fq)*lq := by ring
  change |fp*lp-fq*lq| ≤ _
  rw [split]
  calc
    _ ≤ |fp*(lp-lq)|+|(fp-fq)*lq| := abs_add_le _ _
    _ = fp * |lp-lq|+|fp-fq| * lq := by
      rw [abs_mul,abs_mul,abs_of_nonneg fpr.1,abs_of_nonneg lqr.1]
    _ ≤ |lp-lq|+|fp-fq| * (law.range:ℝ) := by
      exact add_le_add (by nlinarith [abs_nonneg (lp-lq)])
        (mul_le_mul_of_nonneg_left lqr.2 (abs_nonneg (fp-fq)))
    _ ≤ ((law.positionGain:ℝ)*‖P-Q‖+2*(law.directionGain:ℝ)*‖unitNormal p-unitNormal q‖)+
        ((law.fresnelGain:ℝ)*‖unitNormal p-unitNormal q‖)*(law.range:ℝ) := by
      exact add_le_add lbound' (mul_le_mul_of_nonneg_right fbound law.range.coe_nonneg)
    _ = _ := by unfold normalGain; ring

/-- The two graphs share a camera and emitter, not a primary hit. All local
errors are evaluated at the actual graph's primary hit. -/
structure ReflectionComparison where
  camera : Camera
  actual : Horizontal → ℝ
  candidate : Horizontal → ℝ
  actualGradient : Horizontal → Horizontal
  candidateGradient : Horizontal → Horizontal
  actualSlope : ℝ≥0
  candidateSlope : ℝ≥0
  actualLower : ℝ
  actualUpper : ℝ
  actualPerspective : ℝ
  candidateLower : ℝ
  candidateUpper : ℝ
  candidatePerspective : ℝ
  actualAdmission : GraphAdmission camera actual actualSlope actualLower actualUpper actualPerspective
  candidateAdmission : GraphAdmission camera candidate candidateSlope candidateLower candidateUpper candidatePerspective
  emitter : Emitter
  actualScene : SceneBounds camera actualSlope actualLower actualUpper actualPerspective emitter
  candidateScene : SceneBounds camera candidateSlope candidateLower candidateUpper candidatePerspective emitter
  actual_gradient : HasGradientAt actual
    (actualGradient (horizontal (primaryPoint actualAdmission))) (horizontal (primaryPoint actualAdmission))
  candidate_gradient : HasGradientAt candidate
    (candidateGradient (horizontal (primaryPoint candidateAdmission))) (horizontal (primaryPoint candidateAdmission))
  gradientGain : ℝ≥0
  candidate_regular : LipschitzWith gradientGain candidateGradient
  heightError : ℝ
  slopeError : ℝ
  height_bound : |actual (horizontal (primaryPoint actualAdmission))-
    candidate (horizontal (primaryPoint actualAdmission))| ≤ heightError
  slope_bound : ‖actualGradient (horizontal (primaryPoint actualAdmission))-
    candidateGradient (horizontal (primaryPoint actualAdmission))‖ ≤ slopeError

namespace ReflectionComparison

def first (pair : ReflectionComparison) (law : ReflectionLaw) : ℝ :=
  directReflection law pair.camera (primaryPoint pair.actualAdmission)
    (pair.actualGradient (horizontal (primaryPoint pair.actualAdmission)))

def second (pair : ReflectionComparison) (law : ReflectionLaw) : ℝ :=
  directReflection law pair.camera (primaryPoint pair.candidateAdmission)
    (pair.candidateGradient (horizontal (primaryPoint pair.candidateAdmission)))

def allowance (pair : ReflectionComparison) (law : ReflectionLaw) : ℝ :=
  min (law.range:ℝ) ((law.positionGain:ℝ)*
    pointAllowance pair.candidatePerspective pair.candidateSlope pair.heightError +
    normalGain law * normalAllowance pair.candidatePerspective pair.candidateSlope
      pair.heightError pair.slopeError pair.gradientGain)

theorem complete_branches (pair : ReflectionComparison) :
    CompleteBranch pair.actualAdmission pair.emitter
      (pair.actualGradient (horizontal (primaryPoint pair.actualAdmission))) ∧
    CompleteBranch pair.candidateAdmission pair.emitter
      (pair.candidateGradient (horizontal (primaryPoint pair.candidateAdmission))) :=
  ⟨complete_branch_of_admissions pair.actualAdmission pair.actualScene _ pair.actual_gradient,
    complete_branch_of_admissions pair.candidateAdmission pair.candidateScene _ pair.candidate_gradient⟩

theorem discrepancy (pair : ReflectionComparison) (law : ReflectionLaw) :
    |pair.first law-pair.second law| ≤ pair.allowance law := by
  have normal := normal_at_actual_bound pair.actualAdmission pair.candidateAdmission
    pair.actualGradient pair.candidateGradient pair.candidate_regular pair.height_bound pair.slope_bound
  have point := primary_point_displacement_at_actual pair.actualAdmission pair.candidateAdmission
  have point' : ‖primaryPoint pair.actualAdmission-primaryPoint pair.candidateAdmission‖ ≤
      pointAllowance pair.candidatePerspective pair.candidateSlope pair.heightError := by
    exact point.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left pair.height_bound (Real.sqrt_nonneg _))
      (sub_pos.mpr pair.candidateAdmission.contraction).le)
  have optical := directReflection_difference law pair.camera
    (primaryPoint pair.actualAdmission) (primaryPoint pair.candidateAdmission)
    (pair.actualGradient (horizontal (primaryPoint pair.actualAdmission)))
    (pair.candidateGradient (horizontal (primaryPoint pair.candidateAdmission)))
  have gain : 0 ≤ normalGain law := by unfold normalGain; positivity
  have firstRange := directReflection_range law pair.camera (primaryPoint pair.actualAdmission)
    (pair.actualGradient (horizontal (primaryPoint pair.actualAdmission)))
  have secondRange := directReflection_range law pair.camera (primaryPoint pair.candidateAdmission)
    (pair.candidateGradient (horizontal (primaryPoint pair.candidateAdmission)))
  change 0 ≤ pair.first law ∧ pair.first law ≤ law.range at firstRange
  change 0 ≤ pair.second law ∧ pair.second law ≤ law.range at secondRange
  apply le_min
  · exact abs_le.mpr ⟨by linarith [firstRange.1,secondRange.2],by linarith [firstRange.2,secondRange.1]⟩
  · exact optical.trans (add_le_add (mul_le_mul_of_nonneg_left point' law.positionGain.coe_nonneg)
      (mul_le_mul_of_nonneg_left normal gain))

end ReflectionComparison

/-- Complete responses are identified with the two physical branch evaluations
only on retained labels. Omitted labels keep their original bounded charge. -/
theorem direct_reflection_output_bound {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (o : Observation Ω a b) (law : ReflectionLaw) (pair : Ω → ReflectionComparison)
    (first second : Ω → ℝ)
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original)
    (firstRange : ∀ᵐ z ∂o.original, 0 ≤ first z ∧ first z ≤ law.range)
    (secondRange : ∀ᵐ z ∂o.original, 0 ≤ second z ∧ second z ≤ law.range)
    (firstMeaning : ∀ᵐ z ∂o.retained, first z = (pair z).first law)
    (secondMeaning : ∀ᵐ z ∂o.retained, second z = (pair z).second law)
    (allowanceIntegrable : Integrable (fun z => (pair z).allowance law) o.retained)
    {common charged : ℝ}
    (commonBound : (∫ z, (pair z).allowance law ∂o.retained) ≤ common)
    (chargedBound : o.omitted.real univ ≤ charged) :
    |FreeSurfaceVisibilityCoverage.output o second-FreeSurfaceVisibilityCoverage.output o first| ≤
      (common+(law.range:ℝ)*charged)/o.mass := by
  apply FreeSurfaceVisibilityCoverage.retained_omitted_bound o firstIntegrable secondIntegrable
    law.range.coe_nonneg
    (by simpa only [sub_zero] using
      FreeSurfaceVisibilityCoverage.difference_le_oscillation firstRange secondRange)
    allowanceIntegrable _ commonBound chargedBound
  filter_upwards [firstMeaning,secondMeaning] with z hf hg
  rw [hf,hg,abs_sub_comm]
  exact (pair z).discrepancy law

end
end Navier.Semantics.FreeSurfaceNormalStability
