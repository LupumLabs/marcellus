import Navier.Endpoint.HybridTrace
import Navier.Endpoint.TimeStability

/-! One realized release: exact chronology, a closed form at the release point, and a fixed endpoint
against every release time in a declared window. Local bounds remain those of Hybrid.Trace. -/

namespace Navier.Endpoint.Hybrid

set_option autoImplicit false

open scoped NNReal
open Navier.SourceProofs

noncomputable section

variable {ring : Ring} {domain : Spatial.Domain} {stock : ℝ≥0} {velocity : ℝ}
variable {source middle target : Cut ring domain}

def Step.duration (step : Step ring domain stock velocity source target) : ℝ≥0 :=
  match step with
  | .presentDelay duration _ _ _ _ => duration
  | .releasedDelay duration _ _ => duration
  | .absentDelay duration _ _ => duration
  | .release _ _ => 0

def Trace.elapsed {source target : Cut ring domain} : Trace ring domain stock velocity source target → ℝ≥0
  | .nil _ => 0
  | .cons first rest => first.duration + rest.elapsed

/-- Occurrence times retain constructor order, including zero-duration releases. -/
def Trace.releaseTimes {source target : Cut ring domain} : Trace ring domain stock velocity source target → List ℝ≥0
  | .nil _ => []
  | .cons (.presentDelay duration _ _ _ _) rest => rest.releaseTimes.map (duration + ·)
  | .cons (.releasedDelay duration _ _) rest => rest.releaseTimes.map (duration + ·)
  | .cons (.absentDelay duration _ _) rest => rest.releaseTimes.map (duration + ·)
  | .cons (.release _ _) rest => 0 :: rest.releaseTimes

theorem Trace.append_elapsed (first : Trace ring domain stock velocity source middle)
    (rest : Trace ring domain stock velocity middle target) :
    (first.append rest).elapsed = first.elapsed + rest.elapsed := by
  induction first with
  | nil => simp [Trace.append, Trace.elapsed]
  | cons first next ih => simp only [Trace.append, Trace.elapsed, ih, add_assoc]

def Grade.fieldRadius (grade : Grade) : ℝ≥0 :=
  match grade with
  | .present field _ => field
  | .released field => field
  | .initiallyAbsent field => field

def Cut.field (cut : Cut ring domain) : State ring :=
  match cut with
  | .present field _ => field
  | .released field => field
  | .initiallyAbsent field => field

theorem Related.field_bound {actual reference : Cut ring domain} {grade : Grade}
    (related : Related actual reference grade) :
    distance actual.field reference.field ≤ grade.fieldRadius := by
  cases actual <;> cases reference <;> cases grade <;>
    simp only [Related, Cut.field, Grade.fieldRadius] at related ⊢
  all_goals first | exact related | exact related.1

def stationaryDeposit (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0)
    (point : Spatial.Position domain) : State ring :=
  fun i => ((spatialGrid ring domain).barycentric point).amounts stock i

theorem stationaryDeposit_nonnegative (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0)
    (point : Spatial.Position domain) : ∀ i, 0 ≤ stationaryDeposit ring domain stock point i :=
  fun i => (((spatialGrid ring domain).barycentric point).amounts stock i).property

theorem stationaryDeposit_mass (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0)
    (point : Spatial.Position domain) : (∑ i, stationaryDeposit ring domain stock point i) = stock := by
  have total := congrArg (fun amount : ℝ≥0 => (amount : ℝ))
    (((spatialGrid ring domain).barycentric point).amounts_sum stock)
  rw [NNReal.coe_sum] at total
  -- Align the finite enumerations of the ring field and the spatial grid.
  calc
    _ = ∑ i : Fin (spatialGrid ring domain).cells,
        (((spatialGrid ring domain).barycentric point).amounts stock i : ℝ) := by
      apply Finset.sum_congr
      · exact congrArg (fun enumeration : Fintype (Fin ring.cells) => @Finset.univ _ enumeration)
          (Subsingleton.elim _ _)
      · intro i _; rfl
    _ = _ := total

def stationaryEndpoint (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0)
    (field : State ring) (point : Spatial.Position domain) (total release : ℝ) : State ring :=
  ring.endpoint total field + ring.endpoint (total - release) (stationaryDeposit ring domain stock point)

private theorem released_description (trace : Trace ring domain stock velocity source target) :
    match source with
    | .released _ => trace.releaseTimes = [] ∧ ∀ q,
        trace.reference (.released q) = .released (ring.endpoint trace.elapsed q)
    | _ => True := by
  induction trace with
  | nil source =>
    cases source with
    | released _ => exact ⟨rfl, fun q => by simp [Trace.reference, Trace.elapsed, ring.endpoint_zero]⟩
    | present _ _ => trivial
    | initiallyAbsent _ => trivial
  | cons first rest ih =>
    cases first with
    | releasedDelay duration radius field =>
      obtain ⟨none, reference⟩ := ih
      refine ⟨by simp [Trace.releaseTimes, none], ?_⟩
      intro q
      simp only [Trace.reference, Step.reference, Cut.delay]
      rw [reference]
      simp only [Trace.elapsed, Step.duration, NNReal.coe_add, ring.endpoint_add]
    | presentDelay _ _ _ _ _ => trivial
    | absentDelay _ _ _ => trivial
    | release _ _ => trivial

theorem Trace.released_no_release {field : State ring}
    (trace : Trace ring domain stock velocity (.released field) target) : trace.releaseTimes = [] :=
  (released_description trace).1

theorem Trace.released_reference {field : State ring}
    (trace : Trace ring domain stock velocity (.released field) target) (reference : State ring) :
    trace.reference (.released reference) = .released (ring.endpoint trace.elapsed reference) :=
  (released_description trace).2 reference

private theorem advect_add_duration (point : Spatial.Position domain) (velocity first second : ℝ) :
    advect (advect point velocity first) velocity second = advect point velocity (first + second) := by
  simp only [advect, mul_add, AddCircle.coe_add, add_assoc]

private theorem one_release_description (trace : Trace ring domain stock velocity source target) :
    match source, target with
    | .present _ _, .released _ => ∃ cut : ℝ≥0, trace.releaseTimes = [cut] ∧ cut ≤ trace.elapsed ∧
        ∀ field point, trace.reference (.present field point) =
          .released (stationaryEndpoint ring domain stock field (advect point velocity cut)
            trace.elapsed cut)
    | _, _ => True := by
  induction trace with
  | nil source => cases source <;> trivial
  | @cons source middle target first rest ih =>
    cases first with
    | presentDelay duration fieldRadius motionRadius field motion =>
      cases target with
      | present _ _ => trivial
      | initiallyAbsent _ => trivial
      | released _ =>
        obtain ⟨cut, times, within, reference⟩ := ih
        refine ⟨duration + cut, by simp [Trace.releaseTimes, times], ?_, ?_⟩
        · change duration + cut ≤ duration + rest.elapsed
          exact add_le_add le_rfl within
        · intro q point
          simp only [Trace.reference, Step.reference, Cut.delay]
          rw [reference]
          simp only [stationaryEndpoint, Trace.elapsed, Step.duration, NNReal.coe_add, advect_add_duration]
          congr 1
          rw [← ring.endpoint_add]
          congr 1
          congr 1
          ring
    | release residual localReset =>
      cases target with
      | present _ _ => trivial
      | initiallyAbsent _ => trivial
      | released _ =>
        have none := rest.released_no_release
        refine ⟨0, by simp [Trace.releaseTimes, none], by simp [Trace.elapsed, Step.duration], ?_⟩
        intro q point
        simp only [Trace.reference, Step.reference, Cut.release]
        rw [rest.released_reference]
        simp only [Trace.elapsed, Step.duration, zero_add, NNReal.coe_zero, sub_zero, stationaryEndpoint,
          advect, mul_zero, AddCircle.coe_zero, add_zero]
        change Cut.released (ring.endpoint rest.elapsed (q + stationaryDeposit ring domain stock point)) = _
        simp only [Ring.endpoint, map_add]
    | releasedDelay _ _ _ => trivial
    | absentDelay _ _ _ => trivial

theorem Trace.one_release {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock velocity (.present initial point) (.released candidate)) :
    ∃ cut : ℝ≥0, trace.releaseTimes = [cut] ∧ cut ≤ trace.elapsed := by
  obtain ⟨cut, times, within, _⟩ := one_release_description trace
  exact ⟨cut, times, within⟩

theorem Trace.release_time_unique (trace : Trace ring domain stock velocity source target)
    {first second : ℝ≥0} (firstTime : trace.releaseTimes = [first])
    (secondTime : trace.releaseTimes = [second]) : first = second := by
  simpa only [List.cons.injEq, and_true] using firstTime.symm.trans secondTime

theorem Trace.release_time_le_elapsed {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock velocity (.present initial point) (.released candidate)) {cut : ℝ≥0}
    (time : trace.releaseTimes = [cut]) : cut ≤ trace.elapsed := by
  obtain ⟨actual, times, within⟩ := trace.one_release
  rw [← trace.release_time_unique times time]
  exact within

theorem Trace.reference_at_release {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock velocity (.present initial point) (.released candidate)) {cut : ℝ≥0}
    (time : trace.releaseTimes = [cut]) (field : State ring) (referencePoint : Spatial.Position domain) :
    trace.reference (.present field referencePoint) =
      .released (stationaryEndpoint ring domain stock field (advect referencePoint velocity cut)
        trace.elapsed cut) := by
  obtain ⟨actual, times, _, reference⟩ := one_release_description trace
  rw [← trace.release_time_unique times time]
  exact reference field referencePoint

theorem Trace.stationary_reference {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock 0 (.present initial point) (.released candidate)) {cut : ℝ≥0}
    (time : trace.releaseTimes = [cut]) (field : State ring) (referencePoint : Spatial.Position domain) :
    trace.reference (.present field referencePoint) =
      .released (stationaryEndpoint ring domain stock field referencePoint trace.elapsed cut) := by
  simpa only [advect, zero_mul, AddCircle.coe_zero, add_zero] using
    trace.reference_at_release time field referencePoint

theorem Trace.nominal_error {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock 0 (.present initial point) (.released candidate)) {cut : ℝ≥0}
    (time : trace.releaseTimes = [cut]) :
    distance candidate (stationaryEndpoint ring domain stock initial point trace.elapsed cut) ≤
      (trace.grade (Cut.present initial point).zeroGrade).fieldRadius := by
  have bound := trace.from_origin.field_bound
  rw [trace.stationary_reference time] at bound
  exact bound

theorem stationaryEndpoint_time_bound (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0)
    (field : State ring) (point : Spatial.Position domain) (total first second : ℝ)
    (firstTime : first ≤ total) (secondTime : second ≤ total) :
    distance (stationaryEndpoint ring domain stock field point total first)
      (stationaryEndpoint ring domain stock field point total second) ≤
      min (2 * (stock : ℝ)) (2 * (ring.outgoing : ℝ) * stock * |first - second|) := by
  have bound := ring.endpoint_time_bound_of_mass (stationaryDeposit ring domain stock point) stock
    (stationaryDeposit_nonnegative ring domain stock point) (stationaryDeposit_mass ring domain stock point)
    (total - first) (total - second) (sub_nonneg.mpr firstTime) (sub_nonneg.mpr secondTime)
  have difference : (total - first) - (total - second) = second - first := by ring
  simpa only [stationaryEndpoint, distance, Pi.add_apply, add_sub_add_left_eq_sub,
    difference, abs_sub_comm] using bound

def releaseWindowCharge (ring : Ring) (stock : ℝ≥0) (cut lower upper : ℝ) : ℝ :=
  min (2 * (stock : ℝ))
    (2 * (ring.outgoing : ℝ) * stock * max |cut - lower| |upper - cut|)

theorem releaseWindowCharge_nonnegative (ring : Ring) (stock : ℝ≥0) (cut lower upper : ℝ) :
    0 ≤ releaseWindowCharge ring stock cut lower upper := by
  have outgoing : 0 ≤ (ring.outgoing : ℝ) := by exact_mod_cast ring.outgoing_nonneg
  unfold releaseWindowCharge
  positivity

theorem release_window_displacement (lower cut upper time : ℝ)
    (inside : lower ≤ time ∧ time ≤ upper) :
    |cut - time| ≤ max |cut - lower| |upper - cut| := by
  have left := (le_abs_self (cut - lower)).trans (le_max_left |cut - lower| |upper - cut|)
  have right := (le_abs_self (upper - cut)).trans (le_max_right |cut - lower| |upper - cut|)
  apply abs_le.mpr
  constructor <;> linarith [inside.1, inside.2]

/-- The candidate is fixed; each compatible release time receives the same bound. -/
theorem stationaryEndpoint_window_error (ring : Ring) (domain : Spatial.Domain) (stock : ℝ≥0)
    (initial candidate : State ring) (point : Spatial.Position domain)
    (total cut lower upper radius : ℝ≥0)
    (nominal : distance candidate (stationaryEndpoint ring domain stock initial point total cut) ≤ radius)
    (candidateInWindow : lower ≤ cut ∧ cut ≤ upper) (closed : upper ≤ total) :
    ∀ time : ℝ≥0, lower ≤ time → time ≤ upper →
      distance candidate (stationaryEndpoint ring domain stock initial point total time) ≤
        (radius : ℝ) + releaseWindowCharge ring stock cut lower upper := by
  intro time fromLower toUpper
  have outgoing : 0 ≤ (ring.outgoing : ℝ) := by exact_mod_cast ring.outgoing_nonneg
  have coefficient : 0 ≤ 2 * (ring.outgoing : ℝ) * stock := by positivity
  have displacement := release_window_displacement lower cut upper time
    ⟨by exact_mod_cast fromLower, by exact_mod_cast toUpper⟩
  have bound := stationaryEndpoint_time_bound ring domain stock initial point total cut time
    (by exact_mod_cast candidateInWindow.2.trans closed) (by exact_mod_cast toUpper.trans closed)
  have uniform : distance (stationaryEndpoint ring domain stock initial point total cut)
      (stationaryEndpoint ring domain stock initial point total time) ≤
      releaseWindowCharge ring stock cut lower upper :=
    bound.trans (min_le_min_left _ (mul_le_mul_of_nonneg_left displacement coefficient))
  exact (distance_triangle candidate (stationaryEndpoint ring domain stock initial point total cut)
    (stationaryEndpoint ring domain stock initial point total time)).trans (add_le_add nominal uniform)

theorem Trace.window_error {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock 0 (.present initial point) (.released candidate))
    (cut lower upper : ℝ≥0) (release : trace.releaseTimes = [cut])
    (candidateInWindow : lower ≤ cut ∧ cut ≤ upper) (closed : upper ≤ trace.elapsed) :
    ∀ time : ℝ≥0, lower ≤ time → time ≤ upper →
      distance candidate (stationaryEndpoint ring domain stock initial point trace.elapsed time) ≤
        ((trace.grade (Cut.present initial point).zeroGrade).fieldRadius : ℝ) +
          releaseWindowCharge ring stock cut lower upper :=
  stationaryEndpoint_window_error ring domain stock initial candidate point trace.elapsed cut lower upper
    (trace.grade (Cut.present initial point).zeroGrade).fieldRadius
    (trace.nominal_error release) candidateInWindow closed

theorem releaseWindowCharge_zero_rates (ring : Ring) (stock : ℝ≥0) (cut lower upper : ℝ)
    (right : Word.magnitude ring.right.val = 0) (left : Word.magnitude ring.left.val = 0) :
    releaseWindowCharge ring stock cut lower upper = 0 := by
  have zero : ring.outgoing = 0 := by
    simp only [Ring.outgoing, (decode_zero_iff _).mpr right, (decode_zero_iff _).mpr left, add_zero]
  simp only [releaseWindowCharge, zero, Rat.cast_zero, mul_zero, zero_mul]
  exact min_eq_right (by positivity)

theorem releaseWindowCharge_zero_stock (ring : Ring) (cut lower upper : ℝ) :
    releaseWindowCharge ring 0 cut lower upper = 0 := by simp [releaseWindowCharge]

theorem releaseWindowCharge_zero_width (ring : Ring) (stock : ℝ≥0) (cut : ℝ) :
    releaseWindowCharge ring stock cut cut cut = 0 := by
  simp only [releaseWindowCharge, sub_self, abs_zero, max_self, mul_zero]
  exact min_eq_right (by positivity)

theorem Trace.window_error_zero_width {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock 0 (.present initial point) (.released candidate))
    (cut : ℝ≥0) (release : trace.releaseTimes = [cut]) :
    ∀ time : ℝ≥0, cut ≤ time → time ≤ cut →
      distance candidate (stationaryEndpoint ring domain stock initial point trace.elapsed time) ≤
        (trace.grade (Cut.present initial point).zeroGrade).fieldRadius := by
  intro time fromCut toCut
  have same : time = cut := le_antisymm toCut fromCut
  subst time
  exact trace.nominal_error release

theorem Trace.window_error_at_hi {initial candidate : State ring} {point : Spatial.Position domain}
    (trace : Trace ring domain stock 0 (.present initial point) (.released candidate))
    (cut lower upper : ℝ≥0) (release : trace.releaseTimes = [cut])
    (candidateInWindow : lower ≤ cut ∧ cut ≤ upper) (atHi : trace.elapsed = upper) :
    ∀ time : ℝ≥0, lower ≤ time → time ≤ upper →
      distance candidate (stationaryEndpoint ring domain stock initial point trace.elapsed time) ≤
        ((trace.grade (Cut.present initial point).zeroGrade).fieldRadius : ℝ) +
          releaseWindowCharge ring stock cut lower upper :=
  trace.window_error cut lower upper release candidateInWindow (by rw [atHi])

end
end Navier.Endpoint.Hybrid

/-- info: 'Navier.Endpoint.Hybrid.Step.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Step.duration

/-- info: 'Navier.Endpoint.Hybrid.Trace.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.elapsed

/-- info: 'Navier.Endpoint.Hybrid.Trace.releaseTimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.releaseTimes

/-- info: 'Navier.Endpoint.Hybrid.Trace.append_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.append_elapsed

/-- info: 'Navier.Endpoint.Hybrid.Grade.fieldRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Grade.fieldRadius

/-- info: 'Navier.Endpoint.Hybrid.Cut.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Cut.field

/-- info: 'Navier.Endpoint.Hybrid.Related.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Related.field_bound

/-- info: 'Navier.Endpoint.Hybrid.stationaryDeposit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.stationaryDeposit

/-- info: 'Navier.Endpoint.Hybrid.stationaryDeposit_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.stationaryDeposit_nonnegative

/-- info: 'Navier.Endpoint.Hybrid.stationaryDeposit_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.stationaryDeposit_mass

/-- info: 'Navier.Endpoint.Hybrid.stationaryEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.stationaryEndpoint

/-- info: 'Navier.Endpoint.Hybrid.Trace.released_no_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.released_no_release

/-- info: 'Navier.Endpoint.Hybrid.Trace.released_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.released_reference

/-- info: 'Navier.Endpoint.Hybrid.Trace.one_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.one_release

/-- info: 'Navier.Endpoint.Hybrid.Trace.release_time_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.release_time_unique

/-- info: 'Navier.Endpoint.Hybrid.Trace.release_time_le_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.release_time_le_elapsed

/-- info: 'Navier.Endpoint.Hybrid.Trace.reference_at_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.reference_at_release

/-- info: 'Navier.Endpoint.Hybrid.Trace.stationary_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.stationary_reference

/-- info: 'Navier.Endpoint.Hybrid.Trace.nominal_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.nominal_error

/-- info: 'Navier.Endpoint.Hybrid.stationaryEndpoint_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.stationaryEndpoint_time_bound

/-- info: 'Navier.Endpoint.Hybrid.releaseWindowCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.releaseWindowCharge

/-- info: 'Navier.Endpoint.Hybrid.releaseWindowCharge_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.releaseWindowCharge_nonnegative

/-- info: 'Navier.Endpoint.Hybrid.release_window_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.release_window_displacement

/-- info: 'Navier.Endpoint.Hybrid.stationaryEndpoint_window_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.stationaryEndpoint_window_error

/-- info: 'Navier.Endpoint.Hybrid.Trace.window_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.window_error

/-- info: 'Navier.Endpoint.Hybrid.releaseWindowCharge_zero_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.releaseWindowCharge_zero_rates

/-- info: 'Navier.Endpoint.Hybrid.releaseWindowCharge_zero_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.releaseWindowCharge_zero_stock

/-- info: 'Navier.Endpoint.Hybrid.releaseWindowCharge_zero_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.releaseWindowCharge_zero_width

/-- info: 'Navier.Endpoint.Hybrid.Trace.window_error_zero_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.window_error_zero_width

/-- info: 'Navier.Endpoint.Hybrid.Trace.window_error_at_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Hybrid.Trace.window_error_at_hi
