import Navier.Endpoint.Trace
import Navier.Spatial.BarycentricL1

/-! Same-schedule field and packet bounds. Local accuracy and native custody are separate premises. -/

namespace Navier.Endpoint.Hybrid

set_option autoImplicit false

open scoped NNReal

noncomputable section

variable {domain : Spatial.Domain} {grid : Spatial.Grid domain}

def spatialGrid (ring : Ring) (domain : Spatial.Domain) : Spatial.Grid domain :=
  ⟨ring.cells, ring.minimum⟩

def advect (position : Spatial.Position domain) (velocity duration : ℝ) : Spatial.Position domain :=
  position + ((velocity * duration : ℝ) : Spatial.Position domain)

theorem advect_isometry (left right : Spatial.Position domain) (velocity duration : ℝ) :
    dist (advect left velocity duration) (advect right velocity duration) = dist left right := by
  exact dist_add_right _ _ _

theorem circular_half_bound (left right : Spatial.Position domain) :
    dist left right ≤ domain.length / 2 := by
  rw [dist_eq_norm]
  simpa only [abs_of_pos domain.positive] using
    AddCircle.norm_le_half_period domain.length domain.positive.ne' (x := left - right)

def capPosition (domain : Spatial.Domain) (prior localRadius : ℝ≥0) : ℝ≥0 :=
  ⟨min (domain.length / 2) ((prior : ℝ) + localRadius),
    le_min (div_nonneg domain.positive.le (by norm_num)) (by positivity)⟩

theorem motion_error (source reference candidate : Spatial.Position domain) (velocity duration : ℝ)
    (prior localRadius : ℝ≥0) (before : dist source reference ≤ prior)
    (localMotion : dist candidate (advect source velocity duration) ≤ localRadius) :
    dist candidate (advect reference velocity duration) ≤ capPosition domain prior localRadius := by
  apply le_min (circular_half_bound _ _)
  have triangle := dist_triangle candidate (advect source velocity duration) (advect reference velocity duration)
  rw [advect_isometry] at triangle
  linarith

theorem deposit_distance {point otherPoint : Spatial.Position domain}
    (left : Spatial.Barycentric grid point) (right : Spatial.Barycentric grid otherPoint) (stock : ℝ≥0) :
    distance (fun i => (left.amounts stock i : ℝ)) (fun i => (right.amounts stock i : ℝ)) =
      (stock : ℝ) * distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) := by
  simp only [distance, Spatial.Barycentric.amounts, NNReal.coe_mul, ← mul_sub, abs_mul,
    NNReal.abs_eq, Finset.mul_sum]

theorem reset_distance {point otherPoint : Spatial.Position domain}
    (left : Spatial.Barycentric grid point) (right : Spatial.Barycentric grid otherPoint) (stock : ℝ≥0)
    (field reference : Fin grid.cells → ℝ) :
    distance (left.reset stock field) (right.reset stock reference) ≤
      distance field reference + (stock : ℝ) *
        distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) := by
  rw [← deposit_distance left right stock, distance, distance, distance, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Spatial.Barycentric.reset, add_sub_add_comm] using
    abs_add_le (field i - reference i) ((left.amounts stock i : ℝ) - right.amounts stock i)

def resetCharge (grid : Spatial.Grid domain) (stock positionRadius : ℝ≥0) : ℝ≥0 :=
  ⟨(stock : ℝ) * min 2 (2 * (grid.cells : ℝ) * positionRadius / domain.length),
    mul_nonneg stock.property (le_min (by norm_num)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) positionRadius.property)
        domain.positive.le))⟩

/-- The reference deposits at its own position; the native residual uses the actual source. -/
theorem reset_error {point otherPoint : Spatial.Position domain}
    (left : Spatial.Barycentric grid point) (right : Spatial.Barycentric grid otherPoint) (stock : ℝ≥0)
    (source reference candidate : Fin grid.cells → ℝ) (fieldRadius positionRadius residual : ℝ≥0)
    (before : distance source reference ≤ fieldRadius) (position : dist point otherPoint ≤ positionRadius)
    (localReset : distance candidate (left.reset stock source) ≤ residual) :
    distance candidate (right.reset stock reference) ≤
      (fieldRadius : ℝ) + residual + resetCharge grid stock positionRadius := by
  have weights := left.weights_l1 right
  have fraction : 2 * dist point otherPoint / grid.spacing ≤
      2 * (grid.cells : ℝ) * positionRadius / domain.length := by
    rw [Spatial.Grid.spacing, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ domain.positive.le
    nlinarith [mul_le_mul_of_nonneg_right position (by positivity : (0 : ℝ) ≤ grid.cells)]
  have packet := mul_le_mul_of_nonneg_left
    (weights.trans (min_le_min_left 2 fraction)) stock.property
  have reset := reset_distance left right stock source reference
  have triangle := distance_triangle candidate (left.reset stock source) (right.reset stock reference)
  change distance candidate (right.reset stock reference) ≤
    (fieldRadius : ℝ) + residual + (stock : ℝ) * min 2 (2 * (grid.cells : ℝ) * positionRadius / domain.length)
  calc
    _ ≤ (residual : ℝ) + distance (left.reset stock source) (right.reset stock reference) :=
      triangle.trans (add_le_add localReset le_rfl)
    _ ≤ (residual : ℝ) + ((fieldRadius : ℝ) +
        (stock : ℝ) * min 2 (2 * (grid.cells : ℝ) * positionRadius / domain.length)) :=
      add_le_add le_rfl (reset.trans (add_le_add before packet))
    _ = _ := by ring

/-- These cuts are mathematical descriptions, not native owners. -/
inductive Cut (ring : Ring) (domain : Spatial.Domain) where
  | present (field : State ring) (position : Spatial.Position domain)
  | released (field : State ring)
  | initiallyAbsent (field : State ring)

inductive Grade where
  | present (field position : ℝ≥0)
  | released (field : ℝ≥0)
  | initiallyAbsent (field : ℝ≥0)

variable {ring : Ring}

def Related (actual reference : Cut ring domain) (grade : Grade) : Prop :=
  match actual, reference, grade with
  | .present field point, .present other otherPoint, .present fieldRadius positionRadius =>
      distance field other ≤ fieldRadius ∧ dist point otherPoint ≤ positionRadius
  | .released field, .released other, .released radius => distance field other ≤ radius
  | .initiallyAbsent field, .initiallyAbsent other, .initiallyAbsent radius => distance field other ≤ radius
  | _, _, _ => False

def Cut.zeroGrade (cut : Cut ring domain) : Grade :=
  match cut with
  | .present _ _ => .present 0 0
  | .released _ => .released 0
  | .initiallyAbsent _ => .initiallyAbsent 0

theorem Cut.related_zero (cut : Cut ring domain) : Related cut cut cut.zeroGrade := by
  cases cut <;> simp [Related, Cut.zeroGrade, distance]

def Cut.delay (cut : Cut ring domain) (velocity : ℝ) (duration : ℝ≥0) : Cut ring domain :=
  match cut with
  | .present field point => .present (ring.endpoint duration field) (advect point velocity duration)
  | .released field => .released (ring.endpoint duration field)
  | .initiallyAbsent field => .initiallyAbsent (ring.endpoint duration field)

def Cut.release (cut : Cut ring domain) (stock : ℝ≥0) : Cut ring domain :=
  match cut with
  | .present field point => .released (((spatialGrid ring domain).barycentric point).reset stock field)
  | .released field => .released field
  | .initiallyAbsent field => .initiallyAbsent field

def Grade.delay (grade : Grade) (domain : Spatial.Domain) (fieldRadius motionRadius : ℝ≥0) : Grade :=
  match grade with
  | .present field position => .present (field + fieldRadius) (capPosition domain position motionRadius)
  | .released field => .released (field + fieldRadius)
  | .initiallyAbsent field => .initiallyAbsent (field + fieldRadius)

def Grade.release (grade : Grade) (ring : Ring) (domain : Spatial.Domain) (stock residual : ℝ≥0) : Grade :=
  match grade with
  | .present field position => .released (field + residual + resetCharge (spatialGrid ring domain) stock position)
  | .released field => .released field
  | .initiallyAbsent field => .initiallyAbsent field

/-- Only a present packet can take a reset step. All local bounds name actual cuts. -/
inductive Step (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0) (velocity : ℝ) :
    Cut ring domain → Cut ring domain → Type where
  | presentDelay {source candidate : State ring} {point candidatePoint : Spatial.Position domain}
      (duration fieldRadius motionRadius : ℝ≥0)
      (field : distance candidate (ring.endpoint duration source) ≤ fieldRadius)
      (motion : dist candidatePoint (advect point velocity duration) ≤ motionRadius) :
      Step ring domain stock velocity (.present source point) (.present candidate candidatePoint)
  | releasedDelay {source candidate : State ring} (duration fieldRadius : ℝ≥0)
      (field : distance candidate (ring.endpoint duration source) ≤ fieldRadius) :
      Step ring domain stock velocity (.released source) (.released candidate)
  | absentDelay {source candidate : State ring} (duration fieldRadius : ℝ≥0)
      (field : distance candidate (ring.endpoint duration source) ≤ fieldRadius) :
      Step ring domain stock velocity (.initiallyAbsent source) (.initiallyAbsent candidate)
  | release {source candidate : State ring} {point : Spatial.Position domain} (residual : ℝ≥0)
      (localReset : distance candidate (((spatialGrid ring domain).barycentric point).reset stock source) ≤ residual) :
      Step ring domain stock velocity (.present source point) (.released candidate)

variable {stock : ℝ≥0} {velocity : ℝ} {source middle target : Cut ring domain}

def Step.reference (step : Step ring domain stock velocity source target) (reference : Cut ring domain) : Cut ring domain :=
  match step with
  | .presentDelay duration _ _ _ _ => reference.delay velocity duration
  | .releasedDelay duration _ _ => reference.delay velocity duration
  | .absentDelay duration _ _ => reference.delay velocity duration
  | .release _ _ => reference.release stock

def Step.grade (step : Step ring domain stock velocity source target) (grade : Grade) : Grade :=
  match step with
  | .presentDelay _ fieldRadius motionRadius _ _ => grade.delay domain fieldRadius motionRadius
  | .releasedDelay _ fieldRadius _ => grade.delay domain fieldRadius 0
  | .absentDelay _ fieldRadius _ => grade.delay domain fieldRadius 0
  | .release residual _ => grade.release ring domain stock residual

theorem Step.preserves (step : Step ring domain stock velocity source target)
    (reference : Cut ring domain) (grade : Grade) (before : Related source reference grade) :
    Related target (step.reference reference) (step.grade grade) := by
  cases step with
  | presentDelay duration fieldRadius motionRadius field motion =>
    cases reference with
    | present other otherPoint =>
      cases grade with
      | present error positionError =>
        constructor
        · simpa only [NNReal.coe_add, add_comm] using
            ring.endpoint_error duration duration.property _ other _ fieldRadius error field before.1
        · exact motion_error _ _ _ velocity duration positionError motionRadius before.2 motion
      | released _ => cases before
      | initiallyAbsent _ => cases before
    | released _ => cases grade <;> cases before
    | initiallyAbsent _ => cases grade <;> cases before
  | releasedDelay duration fieldRadius field =>
    cases reference with
    | released other =>
      cases grade with
      | released error =>
        simpa only [Related, Step.reference, Step.grade, Cut.delay, Grade.delay, NNReal.coe_add, add_comm] using
          ring.endpoint_error duration duration.property _ other _ fieldRadius error field before
      | present _ _ => cases before
      | initiallyAbsent _ => cases before
    | present _ _ => cases grade <;> cases before
    | initiallyAbsent _ => cases grade <;> cases before
  | absentDelay duration fieldRadius field =>
    cases reference with
    | initiallyAbsent other =>
      cases grade with
      | initiallyAbsent error =>
        simpa only [Related, Step.reference, Step.grade, Cut.delay, Grade.delay, NNReal.coe_add, add_comm] using
          ring.endpoint_error duration duration.property _ other _ fieldRadius error field before
      | present _ _ => cases before
      | released _ => cases before
    | present _ _ => cases grade <;> cases before
    | released _ => cases grade <;> cases before
  | release residual localReset =>
    cases reference with
    | present other otherPoint =>
      cases grade with
      | present error positionError =>
        change distance _ (((spatialGrid ring domain).barycentric otherPoint).reset stock other) ≤
          ((error + residual + resetCharge (spatialGrid ring domain) stock positionError : ℝ≥0) : ℝ)
        rw [NNReal.coe_add, NNReal.coe_add]
        exact reset_error
          ((spatialGrid ring domain).barycentric _) ((spatialGrid ring domain).barycentric otherPoint)
          stock _ other _ error positionError residual before.1 before.2 localReset
      | released _ => cases before
      | initiallyAbsent _ => cases before
    | released _ => cases grade <;> cases before
    | initiallyAbsent _ => cases grade <;> cases before

inductive Trace (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0) (velocity : ℝ) :
    Cut ring domain → Cut ring domain → Type where
  | nil (source : Cut ring domain) : Trace ring domain stock velocity source source
  | cons {source middle target : Cut ring domain} (first : Step ring domain stock velocity source middle)
      (rest : Trace ring domain stock velocity middle target) : Trace ring domain stock velocity source target

def Trace.reference {source target : Cut ring domain} :
    Trace ring domain stock velocity source target → Cut ring domain → Cut ring domain
  | .nil _, reference => reference
  | .cons first rest, reference => rest.reference (first.reference reference)

def Trace.grade {source target : Cut ring domain} : Trace ring domain stock velocity source target → Grade → Grade
  | .nil _, grade => grade
  | .cons first rest, grade => rest.grade (first.grade grade)

theorem Trace.propagates (trace : Trace ring domain stock velocity source target)
    (reference : Cut ring domain) (grade : Grade) (before : Related source reference grade) :
    Related target (trace.reference reference) (trace.grade grade) := by
  induction trace generalizing reference grade with
  | nil => exact before
  | cons first rest ih => exact ih _ _ (first.preserves reference grade before)

/-- The reference starts with the actual origin, then follows its own exact evolution and deposit. -/
theorem Trace.from_origin (trace : Trace ring domain stock velocity source target) :
    Related target (trace.reference source) (trace.grade source.zeroGrade) :=
  trace.propagates source source.zeroGrade source.related_zero

def Trace.append {source middle target : Cut ring domain} :
    Trace ring domain stock velocity source middle → Trace ring domain stock velocity middle target →
      Trace ring domain stock velocity source target
  | .nil _, rest => rest
  | .cons step next, rest => .cons step (next.append rest)

theorem Trace.append_reference (first : Trace ring domain stock velocity source middle)
    (rest : Trace ring domain stock velocity middle target) (reference : Cut ring domain) :
    (first.append rest).reference reference = rest.reference (first.reference reference) := by
  induction first generalizing reference with
  | nil => rfl
  | cons step next ih => exact ih rest _

theorem Trace.append_grade (first : Trace ring domain stock velocity source middle)
    (rest : Trace ring domain stock velocity middle target) (grade : Grade) :
    (first.append rest).grade grade = rest.grade (first.grade grade) := by
  induction first generalizing grade with
  | nil => rfl
  | cons step next ih => exact ih rest _

end

/-- info: 'Navier.Endpoint.Hybrid.spatialGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spatialGrid

/-- info: 'Navier.Endpoint.Hybrid.advect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advect

/-- info: 'Navier.Endpoint.Hybrid.advect_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advect_isometry

/-- info: 'Navier.Endpoint.Hybrid.circular_half_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circular_half_bound

/-- info: 'Navier.Endpoint.Hybrid.capPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capPosition

/-- info: 'Navier.Endpoint.Hybrid.motion_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms motion_error

/-- info: 'Navier.Endpoint.Hybrid.deposit_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deposit_distance

/-- info: 'Navier.Endpoint.Hybrid.reset_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reset_distance

/-- info: 'Navier.Endpoint.Hybrid.resetCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resetCharge

/-- info: 'Navier.Endpoint.Hybrid.reset_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reset_error

/-- info: 'Navier.Endpoint.Hybrid.Cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut

/-- info: 'Navier.Endpoint.Hybrid.Grade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grade

/-- info: 'Navier.Endpoint.Hybrid.Related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Related

/-- info: 'Navier.Endpoint.Hybrid.Cut.zeroGrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.zeroGrade

/-- info: 'Navier.Endpoint.Hybrid.Cut.related_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.related_zero

/-- info: 'Navier.Endpoint.Hybrid.Cut.delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.delay

/-- info: 'Navier.Endpoint.Hybrid.Cut.release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.release

/-- info: 'Navier.Endpoint.Hybrid.Grade.delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grade.delay

/-- info: 'Navier.Endpoint.Hybrid.Grade.release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grade.release

/-- info: 'Navier.Endpoint.Hybrid.Step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Step

/-- info: 'Navier.Endpoint.Hybrid.Step.reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Step.reference

/-- info: 'Navier.Endpoint.Hybrid.Step.grade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Step.grade

/-- info: 'Navier.Endpoint.Hybrid.Step.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Step.preserves

/-- info: 'Navier.Endpoint.Hybrid.Trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace

/-- info: 'Navier.Endpoint.Hybrid.Trace.reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.reference

/-- info: 'Navier.Endpoint.Hybrid.Trace.grade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.grade

/-- info: 'Navier.Endpoint.Hybrid.Trace.propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.propagates

/-- info: 'Navier.Endpoint.Hybrid.Trace.from_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.from_origin

/-- info: 'Navier.Endpoint.Hybrid.Trace.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.append

/-- info: 'Navier.Endpoint.Hybrid.Trace.append_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.append_reference

/-- info: 'Navier.Endpoint.Hybrid.Trace.append_grade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.append_grade


end Navier.Endpoint.Hybrid
