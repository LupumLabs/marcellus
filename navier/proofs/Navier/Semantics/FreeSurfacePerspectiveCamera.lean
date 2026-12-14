import Navier.Semantics.TractionCapBoundary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Physical finite-distance perspective rays on globally admitted Lipschitz
Euclidean graphs. Roots are proved, rather than supplied as visibility data.
The gradient interpretation of a reflected normal is an independent premise.
-/

namespace Navier.Semantics.FreeSurfacePerspectiveCamera

open Set TractionCapBoundary
open scoped RealInnerProductSpace NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure Camera where
  sensor : Horizontal
  aperture : Horizontal
  height : ℝ
  height_pos : 0 < height

def lift (X : Horizontal) (z : ℝ) : Cartesian := WithLp.toLp 2 ![X 0, X 1, z]

def raySlope (c : Camera) : Horizontal := c.height⁻¹ • (c.sensor - c.aperture)

def rayHorizontal (c : Camera) (z : ℝ) : Horizontal := c.sensor - z • raySlope c

def incoming (c : Camera) (t : ℝ) : Cartesian :=
  lift (c.aperture + t • (c.sensor - c.aperture)) (c.height * (1 - t))

def onGraph (η : Horizontal → ℝ) (Y : Cartesian) : Prop := Y 2 = η (horizontal Y)

def residual (c : Camera) (η : Horizontal → ℝ) (z : ℝ) : ℝ := z - η (rayHorizontal c z)

structure GraphAdmission (c : Camera) (η : Horizontal → ℝ) (P : ℝ≥0)
    (lower upper a0 : ℝ) : Prop where
  lipschitz : LipschitzWith P η
  lower_le_upper : lower ≤ upper
  lower_bound : ∀ X, lower ≤ η X
  upper_bound : ∀ X, η X ≤ upper
  below_camera : upper < c.height
  a0_nonneg : 0 ≤ a0
  perspective_bound : ‖c.sensor - c.aperture‖ / c.height ≤ a0
  contraction : a0 * (P : ℝ) < 1

@[simp] theorem horizontal_lift (X : Horizontal) (z : ℝ) : horizontal (lift X z) = X := by
  ext i
  fin_cases i <;> simp [horizontal, lift]

@[simp] theorem lift_vertical (X : Horizontal) (z : ℝ) : lift X z 2 = z := by simp [lift]

theorem lift_norm_sq (X : Horizontal) (z : ℝ) : ‖lift X z‖ ^ 2 = ‖X‖ ^ 2 + z ^ 2 := by
  rw [cartesian_norm_sq, horizontal_lift, lift_vertical]

theorem lift_sub (X Y : Horizontal) (z w : ℝ) : lift X z - lift Y w = lift (X-Y) (z-w) := by
  ext i
  fin_cases i <;> simp [lift]

theorem raySlope_norm (c : Camera) : ‖raySlope c‖ = ‖c.sensor - c.aperture‖ / c.height := by
  simp only [raySlope, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr c.height_pos)]
  ring

theorem rayHorizontal_physical (c : Camera) (z : ℝ) :
    rayHorizontal c z = c.aperture + (1-z/c.height) • (c.sensor-c.aperture) := by
  unfold rayHorizontal raySlope
  module

theorem rayHorizontal_sub (c : Camera) (z w : ℝ) :
    rayHorizontal c z - rayHorizontal c w = (w-z) • raySlope c := by
  unfold rayHorizontal
  module

theorem rayHorizontal_distance (c : Camera) (z w : ℝ) :
    ‖rayHorizontal c z - rayHorizontal c w‖ = |z-w| * ‖raySlope c‖ := by
  rw [rayHorizontal_sub, norm_smul, Real.norm_eq_abs, abs_sub_comm]

theorem incoming_eq_lift (c : Camera) (t : ℝ) :
    incoming c t = lift (rayHorizontal c (c.height*(1-t))) (c.height*(1-t)) := by
  unfold incoming
  rw [rayHorizontal_physical]
  congr 1
  have h : 1 - c.height * (1-t) / c.height = t := by field_simp [c.height_pos.ne']; ring
  rw [h]

variable {c : Camera} {η ζ : Horizontal → ℝ} {P : ℝ≥0} {lower upper a0 : ℝ}

theorem residual_continuous (g : GraphAdmission c η P lower upper a0) :
    Continuous (residual c η) := by
  exact continuous_id.sub (g.lipschitz.continuous.comp
    (continuous_const.sub (continuous_id.smul continuous_const)))

theorem residual_growth (g : GraphAdmission c η P lower upper a0) {z w : ℝ} (hzw : z ≤ w) :
    (1-a0*(P:ℝ))*(w-z) ≤ residual c η w - residual c η z := by
  have lip := g.lipschitz.dist_le_mul (rayHorizontal c w) (rayHorizontal c z)
  rw [Real.dist_eq, dist_eq_norm, rayHorizontal_distance, abs_of_nonneg (sub_nonneg.mpr hzw)] at lip
  have a : ‖raySlope c‖ ≤ a0 := by rw [raySlope_norm]; exact g.perspective_bound
  have bound := mul_le_mul_of_nonneg_left a (show 0 ≤ (P:ℝ) from P.coe_nonneg)
  have bound' := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hzw)
  have signed := le_abs_self (η (rayHorizontal c w) - η (rayHorizontal c z))
  unfold residual
  nlinarith

theorem residual_strictMono (g : GraphAdmission c η P lower upper a0) :
    StrictMono (residual c η) := by
  intro z w hzw
  have hg := residual_growth g hzw.le
  have positive := mul_pos (sub_pos.mpr g.contraction) (sub_pos.mpr hzw)
  linarith

theorem exists_primary (g : GraphAdmission c η P lower upper a0) :
    ∃ z ∈ Icc lower upper, residual c η z = 0 := by
  have left : residual c η lower ≤ 0 := by
    unfold residual
    linarith [g.lower_bound (rayHorizontal c lower)]
  have right : 0 ≤ residual c η upper := by
    unfold residual
    linarith [g.upper_bound (rayHorizontal c upper)]
  exact intermediate_value_Icc g.lower_le_upper (residual_continuous g).continuousOn ⟨left,right⟩

theorem existsUnique_primary (g : GraphAdmission c η P lower upper a0) :
    ∃! z, residual c η z = 0 := by
  obtain ⟨z,_,hz⟩ := exists_primary g
  exact ⟨z,hz,fun w hw => (residual_strictMono g).injective (hw.trans hz.symm)⟩

def primaryHeight (g : GraphAdmission c η P lower upper a0) : ℝ :=
  Classical.choose (exists_primary g)

theorem primaryHeight_spec (g : GraphAdmission c η P lower upper a0) :
    primaryHeight g ∈ Icc lower upper ∧ residual c η (primaryHeight g) = 0 :=
  Classical.choose_spec (exists_primary g)

def primaryPoint (g : GraphAdmission c η P lower upper a0) : Cartesian :=
  lift (rayHorizontal c (primaryHeight g)) (primaryHeight g)

def primaryParameter (g : GraphAdmission c η P lower upper a0) : ℝ :=
  (c.height-primaryHeight g)/c.height

theorem primary_onGraph (g : GraphAdmission c η P lower upper a0) : onGraph η (primaryPoint g) := by
  have root := (primaryHeight_spec g).2
  simpa only [onGraph,primaryPoint,lift_vertical,horizontal_lift,residual,sub_eq_zero] using root

theorem primaryParameter_pos (g : GraphAdmission c η P lower upper a0) :
    0 < primaryParameter g := by
  exact div_pos (sub_pos.mpr ((primaryHeight_spec g).1.2.trans_lt g.below_camera)) c.height_pos

theorem primary_on_incoming (g : GraphAdmission c η P lower upper a0) :
    incoming c (primaryParameter g) = primaryPoint g := by
  rw [incoming_eq_lift]
  have h : c.height*(1-primaryParameter g) = primaryHeight g := by
    unfold primaryParameter
    field_simp [c.height_pos.ne']
    ring
  rw [h]
  rfl

theorem incoming_graph_unique (g : GraphAdmission c η P lower upper a0) {t : ℝ}
    (hit : onGraph η (incoming c t)) : t = primaryParameter g := by
  rw [incoming_eq_lift] at hit
  have root : residual c η (c.height*(1-t)) = 0 := by
    simpa only [onGraph,lift_vertical,horizontal_lift,residual,sub_eq_zero] using hit
  have same := (residual_strictMono g).injective (root.trans (primaryHeight_spec g).2.symm)
  unfold primaryParameter
  apply (eq_div_iff c.height_pos.ne').mpr
  nlinarith

/-- The unique positive primary intersection is the first one; no root predicate is assumed. -/
theorem primary_first (g : GraphAdmission c η P lower upper a0) {t : ℝ}
    (_positive : 0 < t) (before : t < primaryParameter g) : ¬ onGraph η (incoming c t) := by
  intro hit
  exact (ne_of_lt before) (incoming_graph_unique g hit)

theorem primary_height_displacement (gη : GraphAdmission c η P lower upper a0)
    (gζ : GraphAdmission c ζ P lower upper a0) {e0 : ℝ}
    (uniform : ∀ X, |η X-ζ X| ≤ e0) :
    |primaryHeight gη-primaryHeight gζ| ≤ e0/(1-a0*(P:ℝ)) := by
  let z := primaryHeight gη
  let w := primaryHeight gζ
  have zroot : z = η (rayHorizontal c z) := sub_eq_zero.mp (primaryHeight_spec gη).2
  have wroot : w = ζ (rayHorizontal c w) := sub_eq_zero.mp (primaryHeight_spec gζ).2
  have lip := gη.lipschitz.dist_le_mul (rayHorizontal c z) (rayHorizontal c w)
  rw [Real.dist_eq,dist_eq_norm,rayHorizontal_distance] at lip
  have tri := abs_sub_le (η (rayHorizontal c z)) (η (rayHorizontal c w)) (ζ (rayHorizontal c w))
  have a : ‖raySlope c‖ ≤ a0 := by rw [raySlope_norm]; exact gη.perspective_bound
  have mul := mul_le_mul_of_nonneg_right a (abs_nonneg (z-w))
  have mul' := mul_le_mul_of_nonneg_left mul (show 0 ≤ (P:ℝ) from P.coe_nonneg)
  have basic : |z-w| ≤ (P:ℝ)*(|z-w| *‖raySlope c‖)+e0 := by
    calc
      |z-w| = |η (rayHorizontal c z)-ζ (rayHorizontal c w)| :=
        congrArg abs (congrArg₂ (fun x y : ℝ => x-y) zroot wroot)
      _ ≤ _ := tri.trans (add_le_add lip (uniform _))
  apply (le_div_iff₀ (sub_pos.mpr gη.contraction)).mpr
  change |z-w| *(1-a0*(P:ℝ)) ≤ e0
  nlinarith

theorem primary_horizontal_displacement (gη : GraphAdmission c η P lower upper a0)
    (gζ : GraphAdmission c ζ P lower upper a0) {e0 : ℝ}
    (uniform : ∀ X, |η X-ζ X| ≤ e0) :
    ‖horizontal (primaryPoint gη)-horizontal (primaryPoint gζ)‖ ≤
      a0*e0/(1-a0*(P:ℝ)) := by
  simp only [primaryPoint,horizontal_lift,rayHorizontal_distance]
  have hz := primary_height_displacement gη gζ uniform
  have a : ‖raySlope c‖ ≤ a0 := by rw [raySlope_norm]; exact gη.perspective_bound
  calc
    _ ≤ |primaryHeight gη-primaryHeight gζ| *a0 := mul_le_mul_of_nonneg_left a (abs_nonneg _)
    _ ≤ (e0/(1-a0*(P:ℝ)))*a0 := mul_le_mul_of_nonneg_right hz gη.a0_nonneg
    _ = _ := by ring

theorem primary_point_displacement (gη : GraphAdmission c η P lower upper a0)
    (gζ : GraphAdmission c ζ P lower upper a0) {e0 : ℝ} (e0_nonneg : 0 ≤ e0)
    (uniform : ∀ X, |η X-ζ X| ≤ e0) :
    ‖primaryPoint gη-primaryPoint gζ‖ ≤
      Real.sqrt (1+a0^2)*e0/(1-a0*(P:ℝ)) := by
  let A := e0/(1-a0*(P:ℝ))
  have hA : 0 ≤ A := div_nonneg e0_nonneg (sub_pos.mpr gη.contraction).le
  have hx := primary_horizontal_displacement gη gζ uniform
  have hz := primary_height_displacement gη gζ uniform
  have hx' : ‖rayHorizontal c (primaryHeight gη)-rayHorizontal c (primaryHeight gζ)‖ ≤ a0*A := by
    simpa only [primaryPoint,horizontal_lift, A,mul_div_assoc] using hx
  have hs : Real.sqrt (1+a0^2)^2 = 1+a0^2 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (1+a0^2)
  have hxx := pow_le_pow_left₀ (norm_nonneg _) hx' 2
  have hzz := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have sq : ‖primaryPoint gη-primaryPoint gζ‖^2 ≤ (Real.sqrt (1+a0^2)*A)^2 := by
    unfold primaryPoint
    rw [lift_sub,lift_norm_sq]
    rw [sq_abs] at hzz
    nlinarith
  have final : ‖primaryPoint gη-primaryPoint gζ‖ ≤ Real.sqrt (1+a0^2)*A := by
    nlinarith [norm_nonneg (primaryPoint gη-primaryPoint gζ), mul_nonneg hs0 hA]
  simpa only [A,mul_div_assoc] using final

def unitNormal (p : Horizontal) : Cartesian := (jacobian p)⁻¹ • normal p

def view (c : Camera) : Cartesian := unitNormal (raySlope c)

def reflected (c : Camera) (p : Horizontal) : Cartesian :=
  (2 * inner ℝ (unitNormal p) (view c)) • unitNormal p - view c

def reflectionCoefficient (c : Camera) (p : Horizontal) : ℝ :=
  2*(1+inner ℝ p (raySlope c))/(jacobian p ^ 2 * jacobian (raySlope c))

def coneCorrection (P a0 : ℝ) : ℝ := 2*(1+P*a0)*P

def horizontalUpper (P a0 : ℝ) : ℝ := a0+coneCorrection P a0

def verticalLower (P a0 : ℝ) : ℝ :=
  2*(1-P*a0)/((1+P^2)*radiusJacobian a0)-1

theorem jacobian_pos (p : Horizontal) : 0 < jacobian p :=
  lt_of_lt_of_le (by norm_num) (one_le_radiusJacobian ‖p‖)

theorem normal_inner (p q : Horizontal) : inner ℝ (normal p) (normal q) = 1+inner ℝ p q := by
  simp [normal,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem normal_norm (p : Horizontal) : ‖normal p‖ = jacobian p := by
  have sq : ‖normal p‖^2 = 1+‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,normal_inner,real_inner_self_eq_norm_sq]
  have js := radiusJacobian_sq ‖p‖
  change ‖normal p‖ = radiusJacobian ‖p‖
  nlinarith [norm_nonneg (normal p),radiusJacobian_nonneg ‖p‖]

theorem unitNormal_norm (p : Horizontal) : ‖unitNormal p‖ = 1 := by
  rw [unitNormal,norm_smul,normal_norm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (jacobian_pos p))]
  exact inv_mul_cancel₀ (jacobian_pos p).ne'

theorem view_norm (c : Camera) : ‖view c‖ = 1 := unitNormal_norm _

theorem reflected_norm (c : Camera) (p : Horizontal) : ‖reflected c p‖ = 1 := by
  have sq : ‖reflected c p‖^2 = 1 := by
    rw [reflected,norm_sub_sq_real,norm_smul,inner_smul_left,unitNormal_norm,view_norm]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs,starRingEnd_apply,star_trivial]
    ring
  nlinarith [norm_nonneg (reflected c p)]

theorem unitNormal_horizontal (p : Horizontal) : horizontal (unitNormal p) = -(jacobian p)⁻¹ • p := by
  ext i
  fin_cases i <;> simp [horizontal,unitNormal,normal]

theorem unitNormal_vertical (p : Horizontal) : unitNormal p 2 = (jacobian p)⁻¹ := by
  simp [unitNormal,normal]

theorem unitNormal_view_inner (c : Camera) (p : Horizontal) :
    inner ℝ (unitNormal p) (view c) = (jacobian p)⁻¹ *
      (jacobian (raySlope c))⁻¹ * (1+inner ℝ p (raySlope c)) := by
  simp only [unitNormal,view,real_inner_smul_left,inner_smul_right,normal_inner]
  ring

theorem reflection_horizontal (c : Camera) (p : Horizontal) :
    horizontal (reflected c p) = (jacobian (raySlope c))⁻¹ • raySlope c -
      reflectionCoefficient c p • p := by
  have jp := (jacobian_pos p).ne'
  have ja := (jacobian_pos (raySlope c)).ne'
  unfold reflected
  rw [unitNormal_view_inner]
  ext i
  fin_cases i <;>
    simp [horizontal,view,unitNormal,normal,reflectionCoefficient] <;> field_simp <;> ring

theorem reflection_vertical (c : Camera) (p : Horizontal) :
    reflected c p 2 = reflectionCoefficient c p - (jacobian (raySlope c))⁻¹ := by
  have jp := (jacobian_pos p).ne'
  have ja := (jacobian_pos (raySlope c)).ne'
  unfold reflected
  rw [unitNormal_view_inner]
  simp [view,unitNormal,normal,reflectionCoefficient]
  field_simp

theorem view_physical (c : Camera) :
    view c = (Real.sqrt (c.height^2+‖c.sensor-c.aperture‖^2))⁻¹ •
      lift (-(c.sensor-c.aperture)) c.height := by
  have hd := c.height_pos.ne'
  have ja := jacobian_pos (raySlope c)
  have ratio := raySlope_norm c
  have js := radiusJacobian_sq ‖raySlope c‖
  change jacobian (raySlope c)^2 = 1+‖raySlope c‖^2 at js
  have length_sq : (c.height*jacobian (raySlope c))^2 = c.height^2+‖c.sensor-c.aperture‖^2 := by
    rw [mul_pow,js,ratio]
    field_simp
  have length : Real.sqrt (c.height^2+‖c.sensor-c.aperture‖^2) = c.height*jacobian (raySlope c) := by
    have ss := Real.sq_sqrt (show 0 ≤ c.height^2+‖c.sensor-c.aperture‖^2 by positivity)
    nlinarith [Real.sqrt_nonneg (c.height^2+‖c.sensor-c.aperture‖^2),mul_pos c.height_pos ja]
  rw [length]
  ext i
  fin_cases i <;> simp [view,unitNormal,normal,raySlope,lift] <;> field_simp <;> ring

/-- Only actual normalized reflection is enclosed; no direction certificate is assumed. -/
theorem coefficient_bounds (g : GraphAdmission c η P lower upper a0) (p : Horizontal)
    (hp : ‖p‖ ≤ (P:ℝ)) :
    2*(1-(P:ℝ)*a0)/((1+(P:ℝ)^2)*radiusJacobian a0) ≤ reflectionCoefficient c p ∧
      0 ≤ reflectionCoefficient c p ∧ reflectionCoefficient c p ≤ 2*(1+(P:ℝ)*a0) := by
  have ha0 := g.a0_nonneg
  have a : ‖raySlope c‖ ≤ a0 := by rw [raySlope_norm]; exact g.perspective_bound
  have product : ‖p‖*‖raySlope c‖ ≤ (P:ℝ)*a0 :=
    mul_le_mul hp a (norm_nonneg _) P.coe_nonneg
  have dot := abs_real_inner_le_norm p (raySlope c)
  have dot_bounds : -(P:ℝ)*a0 ≤ inner ℝ p (raySlope c) ∧ inner ℝ p (raySlope c) ≤ (P:ℝ)*a0 := by
    have h := abs_le.mp (dot.trans product)
    constructor <;> linarith [h.1,h.2]
  have numerator : 0 ≤ 2*(1-(P:ℝ)*a0) := by nlinarith [g.contraction]
  have denominator_one : 1 ≤ jacobian p ^ 2 * jacobian (raySlope c) := by
    have jp := one_le_radiusJacobian ‖p‖
    have ja := one_le_radiusJacobian ‖raySlope c‖
    change 1 ≤ radiusJacobian ‖p‖ ^ 2 * radiusJacobian ‖raySlope c‖
    nlinarith
  have denominator_upper : jacobian p ^ 2 * jacobian (raySlope c) ≤
      (1+(P:ℝ)^2)*radiusJacobian a0 := by
    have jp := radiusJacobian_sq ‖p‖
    have ja := radiusJacobian_mono (norm_nonneg (raySlope c)) a
    have p2 := pow_le_pow_left₀ (norm_nonneg p) hp 2
    change radiusJacobian ‖p‖ ^ 2 * radiusJacobian ‖raySlope c‖ ≤ _
    rw [jp]
    exact mul_le_mul (by linarith) ja (radiusJacobian_nonneg _) (by positivity)
  have denpos : 0 < jacobian p ^ 2 * jacobian (raySlope c) := by
    have jp := jacobian_pos p
    have ja := jacobian_pos (raySlope c)
    positivity
  have bigpos : 0 < (1+(P:ℝ)^2)*radiusJacobian a0 := by
    have := one_le_radiusJacobian a0
    positivity
  unfold reflectionCoefficient
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 2*(1-(P:ℝ)*a0)/(jacobian p ^ 2 * jacobian (raySlope c)) :=
        div_le_div_of_nonneg_left numerator denpos denominator_upper
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [dot_bounds.1]) denpos.le
  · exact div_nonneg (by linarith [dot_bounds.1]) denpos.le
  · apply (div_le_iff₀ denpos).mpr
    have nz : 0 ≤ 2*(1+(P:ℝ)*a0) := by positivity
    have expanded := mul_le_mul_of_nonneg_left denominator_one nz
    nlinarith [dot_bounds.2]

theorem reflection_enclosure (g : GraphAdmission c η P lower upper a0) (p : Horizontal)
    (hp : ‖p‖ ≤ (P:ℝ)) :
    verticalLower P a0 ≤ reflected c p 2 ∧
      ‖horizontal (reflected c p)‖ ≤ horizontalUpper P a0 ∧
      ‖horizontal (reflected c p) - (jacobian (raySlope c))⁻¹ • raySlope c‖ ≤ coneCorrection P a0 := by
  have ha0 := g.a0_nonneg
  have cb := coefficient_bounds g p hp
  have jp := jacobian_pos (raySlope c)
  have ja := one_le_radiusJacobian ‖raySlope c‖
  have invle : (jacobian (raySlope c))⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ ja
  have an : ‖raySlope c‖ ≤ a0 := by rw [raySlope_norm]; exact g.perspective_bound
  have correction : ‖reflectionCoefficient c p • p‖ ≤ coneCorrection P a0 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg cb.2.1]
    exact mul_le_mul cb.2.2 hp (norm_nonneg _) (by positivity)
  have first : verticalLower P a0 ≤ reflected c p 2 := by
    rw [reflection_vertical]
    unfold verticalLower
    linarith [cb.1]
  have third : ‖horizontal (reflected c p) - (jacobian (raySlope c))⁻¹ • raySlope c‖ ≤ coneCorrection P a0 := by
    rw [reflection_horizontal,sub_sub_cancel_left,norm_neg]
    exact correction
  refine ⟨first,?_,third⟩
  rw [reflection_horizontal]
  calc
    _ ≤ ‖(jacobian (raySlope c))⁻¹ • raySlope c‖+‖reflectionCoefficient c p • p‖ := norm_sub_le _ _
    _ ≤ a0+coneCorrection P a0 := by
      apply add_le_add _ correction
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr jp)]
      exact (mul_le_mul_of_nonneg_right invle (norm_nonneg _)).trans (by simpa using an)
    _ = _ := rfl

theorem reflection_component_enclosure (g : GraphAdmission c η P lower upper a0) (p : Horizontal)
    (hp : ‖p‖ ≤ (P:ℝ)) (i : Fin 2) :
    (jacobian (raySlope c))⁻¹ * raySlope c i - coneCorrection P a0 ≤ horizontal (reflected c p) i ∧
      horizontal (reflected c p) i ≤ (jacobian (raySlope c))⁻¹ * raySlope c i + coneCorrection P a0 := by
  have h := (reflection_enclosure g p hp).2.2
  have coord := (PiLp.norm_apply_le (horizontal (reflected c p) -
    (jacobian (raySlope c))⁻¹ • raySlope c) i).trans h
  rw [Real.norm_eq_abs] at coord
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at coord
  exact ⟨by linarith [(abs_le.mp coord).1], by linarith [(abs_le.mp coord).2]⟩

theorem primary_horizontal_box (g : GraphAdmission c η P lower upper a0) (i : Fin 2) :
    min (rayHorizontal c lower i) (rayHorizontal c upper i) ≤ horizontal (primaryPoint g) i ∧
      horizontal (primaryPoint g) i ≤ max (rayHorizontal c lower i) (rayHorizontal c upper i) := by
  have bounds := (primaryHeight_spec g).1
  simp only [primaryPoint,horizontal_lift]
  by_cases sign : 0 ≤ raySlope c i
  · have hl : rayHorizontal c upper i ≤ rayHorizontal c (primaryHeight g) i := by
      simp only [rayHorizontal,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      nlinarith [bounds.2]
    have hu : rayHorizontal c (primaryHeight g) i ≤ rayHorizontal c lower i := by
      simp only [rayHorizontal,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      nlinarith [bounds.1]
    exact ⟨(min_le_right _ _).trans hl,hu.trans (le_max_left _ _)⟩
  · have hl : rayHorizontal c lower i ≤ rayHorizontal c (primaryHeight g) i := by
      simp only [rayHorizontal,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      nlinarith [bounds.1]
    have hu : rayHorizontal c (primaryHeight g) i ≤ rayHorizontal c upper i := by
      simp only [rayHorizontal,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      nlinarith [bounds.2]
    exact ⟨(min_le_left _ _).trans hl,hu.trans (le_max_right _ _)⟩

/-- A physical gradient inherits the global Euclidean Lipschitz slope bound. -/
theorem slope_norm_of_gradient (g : GraphAdmission c η P lower upper a0) (p : Horizontal)
    (gradient : HasGradientAt η p (horizontal (primaryPoint g))) : ‖p‖ ≤ (P:ℝ) := by
  have h : ‖fderiv ℝ η (horizontal (primaryPoint g))‖ ≤ (P:ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ g.lipschitz
  rw [gradient.hasFDerivAt.fderiv] at h
  simpa using h

end
end Navier.Semantics.FreeSurfacePerspectiveCamera

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.onGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.onGraph
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.horizontal_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.horizontal_lift
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift_vertical
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift_norm_sq
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift_sub
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope_norm
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_physical
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_sub
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_distance
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_eq_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_eq_lift
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual_continuous
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual_growth
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual_strictMono
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.exists_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.exists_primary
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.existsUnique_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.existsUnique_primary
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight_spec
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_onGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_onGraph
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter_pos
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_on_incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_on_incoming
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_graph_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_graph_unique
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_first
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_height_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_height_displacement
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_displacement
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_point_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_point_displacement
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflected
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflectionCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflectionCoefficient
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.coneCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.coneCorrection
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.horizontalUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.horizontalUpper
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.verticalLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.verticalLower
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.jacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.jacobian_pos
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.normal_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.normal_inner
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.normal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.normal_norm
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_norm
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view_norm
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflected_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflected_norm
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_horizontal
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_vertical
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_view_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_view_inner
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_horizontal
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_vertical
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view_physical
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.coefficient_bounds
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_enclosure
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_component_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_component_enclosure
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_box
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.slope_norm_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.slope_norm_of_gradient
