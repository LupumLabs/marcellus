import Navier.Tunnel.FirstEvent.AffineFaces
import Navier.FirstEventSource.Soundness
import Navier.ProbeImpedance.Source

/-! Join checked normalized face intervals to the first-event checker's signed
SI velocity words and its real swept-path theorem. -/

namespace Navier.Tunnel.FirstEvent.AffineGateWords

open MeasureTheory
open Aeneas.Std
open Navier.FirstEventSource
open NavierFirstEventSource
open NavierLocalVelocitySource.local_velocity_interval
open LocalVelocity (Problem endpointValue)
open ProbeImpedance (GoalEnergyWitness selectGoalEnergy)

noncomputable section

/-- Native first-gate positions and SI rates use the same dyadic unit. -/
def unit : ℝ := 1 / (2 : ℝ) ^ 24

private theorem unit_pos : 0 < unit := by norm_num [unit]

/-- Face endpoints encode normalized velocities as numerators over `denominator`. -/
def denominator : ℤ := (LocalVelocity.scale : ℤ) ^ 2

private theorem denominator_pos : 0 < denominator := by norm_num [denominator, LocalVelocity.scale]

def lateralWord (command : ℤ) : Axis → ℤ
  | .x => 0
  | .y => command
  | .z => 0

def velocityNumerator (endpoint inlet command : ℤ) : ℤ := endpoint * inlet + denominator * command

def velocityFloor (endpoint inlet command : ℤ) : ℤ :=
  velocityNumerator endpoint inlet command / denominator

def velocityCeil (endpoint inlet command : ℤ) : ℤ :=
  let n := velocityNumerator endpoint inlet command
  n / denominator + if n % denominator = 0 then 0 else 1

private theorem euclidean_outward (n : ℤ) :
    (n / denominator) * denominator ≤ n ∧
      n ≤ (n / denominator + if n % denominator = 0 then 0 else 1) * denominator := by
  have divided := Int.emod_add_ediv_mul n denominator
  refine ⟨?_, ?_⟩
  · have remainder := Int.emod_nonneg n denominator_pos.ne'
    linarith only [divided, remainder]
  · have remainder := Int.emod_lt_of_pos n denominator_pos
    by_cases exactRemainder : n % denominator = 0
    · rw [if_pos exactRemainder, add_zero]
      simpa only [exactRemainder, zero_add] using divided.ge
    · rw [if_neg exactRemainder, add_mul, one_mul]
      linarith only [divided, remainder]

private theorem decode_numerator (endpoint inlet command : ℤ) :
    ((velocityNumerator endpoint inlet command : ℤ) : ℝ) / (denominator : ℝ) * unit =
      ((inlet : ℝ) * unit) * endpointValue endpoint + (command : ℝ) * unit := by
  norm_num [velocityNumerator, denominator, endpointValue, LocalVelocity.scale]
  ring

/-- Signed floor and ceiling enclose the commanded rate after decoding, including
negative numerators and exact division. -/
theorem rounded_velocity (endpoint inlet command : ℤ) :
    (velocityFloor endpoint inlet command : ℝ) * unit ≤
        ((inlet : ℝ) * unit) * endpointValue endpoint + (command : ℝ) * unit ∧
      ((inlet : ℝ) * unit) * endpointValue endpoint + (command : ℝ) * unit ≤
        (velocityCeil endpoint inlet command : ℝ) * unit := by
  have dpos : (0 : ℝ) < (denominator : ℝ) := by exact_mod_cast denominator_pos
  obtain ⟨floor, ceil⟩ := euclidean_outward (velocityNumerator endpoint inlet command)
  rw [← decode_numerator]
  constructor
  · apply mul_le_mul_of_nonneg_right _ unit_pos.le
    apply (le_div_iff₀ dpos).mpr
    unfold velocityFloor
    exact_mod_cast floor
  · apply mul_le_mul_of_nonneg_right _ unit_pos.le
    apply (div_le_iff₀ dpos).mpr
    unfold velocityCeil
    exact_mod_cast ceil

/-- A checked interval covers one normalized face rate. -/
def IntervalEncloses (bounds : LocalVelocityBounds) (rate : ℝ) : Prop :=
  endpointValue bounds.lower.val ≤ rate ∧ rate ≤ endpointValue bounds.upper.val

section SourceIntervals

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- The selected goal energy can use the direct current, an impedance, or the
smaller of both. The two correspondences identify the centre and the face row. -/
theorem IntervalEncloses.of_selected [DecidableEq E] {P : Problem V E}
    {exactPotential : V → ℝ} {rate : ℝ} {bounds : LocalVelocityBounds}
    (T : SharedPrimal.GroundedForest P.graph)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (solves : P.graph.apply exactPotential = P.load) (face : P.observation exactPotential = rate)
    (bound : U64) (primal : U128) (path : SharedPrimal.PathPreparation T bound)
    (residual : SharedPrimal.ResidualPreparation P.primalResidual bound primal)
    (center : I64) (direct : U128) (observation : SharedPrimal.CheckedObservation P center direct)
    (zeroDual : P.dualTrial = fun _ => 0) (impedance : Option U128)
    (impedanceWitness : ∀ word, impedance = some word → GoalEnergyWitness P word)
    (radius : U32)
    (called : check_local_velocity_interval center primal (selectGoalEnergy direct impedance) radius =
      .ok (some bounds)) : IntervalEncloses bounds rate := by
  rw [← face]
  obtain ⟨directWitness, centerEq⟩ :=
    ProbeImpedance.direct_goal_witness P center direct conductance observation zeroDual
  exact ProbeImpedance.selected_interval_encloses P T conductance exactPotential solves
    bound primal path residual center centerEq direct impedance directWitness impedanceWitness
    radius bounds called

/-- The exact branch can return a singleton when the primal residual or the
selected goal energy is zero. It supplies the same endpoint contract. -/
theorem IntervalEncloses.of_exact {P : Problem V E} {exactPotential : V → ℝ}
    {rate : ℝ} {bounds : LocalVelocityBounds}
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (solves : P.graph.apply exactPotential = P.load) (face : P.observation exactPotential = rate)
    (center : I64) (direct : U128) (observation : SharedPrimal.CheckedObservation P center direct)
    (zeroDual : P.dualTrial = fun _ => 0) (impedance : Option U128)
    (impedanceWitness : ∀ word, impedance = some word → GoalEnergyWitness P word)
    (zero : P.primalResidual = (fun _ => 0) ∨ (selectGoalEnergy direct impedance).val = 0)
    (called : exact_local_velocity_interval center = .ok bounds) :
    IntervalEncloses bounds rate := by
  rw [← face]
  obtain ⟨directWitness, centerEq⟩ :=
    ProbeImpedance.direct_goal_witness P center direct conductance observation zeroDual
  obtain ⟨lo, hi⟩ := ProbeImpedance.selected_exact_interval_encloses P exactPotential solves
    center centerEq direct impedance directWitness impedanceWitness observation.flow observation.balance
    zero bounds called
  exact ⟨lo.le, hi.ge⟩

end SourceIntervals

/-- The hull contains the checked interval at each endpoint of each named cell.
The `sound` field uses the affine face interval theorems with the
face observation and finite-volume graph correspondences supplied. -/
structure EndpointHull {Cell : Type*} (field : AffineField Cell) where
  lower : Axis → ℤ
  upper : Axis → ℤ
  interval : Cell → Axis → Bool → LocalVelocityBounds
  sound : ∀ cell i side, IntervalEncloses (interval cell i side) (field.normalizedFace cell i side)
  lower_le : ∀ cell i side, lower i ≤ (interval cell i side).lower.val
  upper_ge : ∀ cell i side, (interval cell i side).upper.val ≤ upper i

private theorem EndpointHull.encloses {Cell : Type*} {field : AffineField Cell}
    (hull : EndpointHull field) (cell : Cell) (i : Axis) (side : Bool) :
    endpointValue (hull.lower i) ≤ field.normalizedFace cell i side ∧
      field.normalizedFace cell i side ≤ endpointValue (hull.upper i) := by
  have monotone : Monotone endpointValue := by
    intro a b hab
    unfold endpointValue
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (sq_nonneg _)
  exact ⟨(monotone (hull.lower_le cell i side)).trans (hull.sound cell i side).1,
    (hull.sound cell i side).2.trans (monotone (hull.upper_ge cell i side))⟩

/-- The bridge from two affine face intervals per cell and axis to the
pointwise rate bounds expected by the decoded first-event checker. -/
theorem local_enclosure {Cell : Type*} {field : AffineField Cell}
    {p : Path} {input : FirstEventInput} {inlet command : ℤ} (inlet_pos : 0 < inlet)
    (hull : EndpointHull field)
    (lower_words : ∀ i, (sourceAxis input i).velocity_lower.val =
      velocityFloor (hull.lower i) inlet (lateralWord command i))
    (upper_words : ∀ i, (sourceAxis input i).velocity_upper.val =
      velocityCeil (hull.upper i) inlet (lateralWord command i))
    (trace : p.FollowsAffineField (decode unit input) field ((inlet : ℝ) * unit)
      ((command : ℝ) * unit)) :
    ∀ i, ∀ᵐ t ∂volume, 0 ≤ t → t < p.endTime → t ≤ (decode unit input).latest →
      (decode unit input).corridor.Contains (p.position t) →
      (decode unit input).velocityLower i ≤ p.velocity t i ∧
        p.velocity t i ≤ (decode unit input).velocityUpper i := by
  apply trace.local_enclosure (mul_pos (by exact_mod_cast inlet_pos) unit_pos) hull.encloses
  intro i
  simp only [decode, decodeWord, lower_words, upper_words]
  have lo := (rounded_velocity (hull.lower i) inlet (lateralWord command i)).1
  have hi := (rounded_velocity (hull.upper i) inlet (lateralWord command i)).2
  cases i <;> simpa only [lateralWord, Int.cast_zero, zero_mul, add_zero, Point.withLateralCommand]
    using And.intro lo hi

/-- On an admitted real continuation in the checked geometry, the first finish
has the class returned by the emitted checker. Endpoint certificates bind the
field. The affine trace and integral law bind the path to that field. -/
theorem first_finish {Cell : Type*} {field : AffineField Cell} {g : Geometry}
    {p : Path} {input : FirstEventInput} {cls : FirstFinishClass} {inlet command : ℤ}
    (inlet_pos : 0 < inlet) (hull : EndpointHull field)
    (lower_words : ∀ i, (sourceAxis input i).velocity_lower.val =
      velocityFloor (hull.lower i) inlet (lateralWord command i))
    (upper_words : ∀ i, (sourceAxis input i).velocity_upper.val =
      velocityCeil (hull.upper i) inlet (lateralWord command i))
    (accepted : check_first_event input = .ok (.Ok cls)) (coverage : g.Covers (decode unit input))
    (start : p.position 0 = (decode unit input).start) (end_nonneg : 0 ≤ p.endTime)
    (continuous : ContinuousOn p.position (Set.Icc 0 p.endTime))
    (integral_law : ∀ i {s t : ℝ}, 0 ≤ s → s ≤ t → t < p.endTime →
      IntervalIntegrable (fun u => p.velocity u i) volume s t ∧
        p.position t i - p.position s i = ∫ u in s..t, p.velocity u i)
    (trace : p.FollowsAffineField (decode unit input) field ((inlet : ℝ) * unit)
      ((command : ℝ) * unit))
    (prolongs : p.Prolongs g (decode unit input)) :
    ∃ τ, FirstFinish g (decode unit input) p (decodeClass cls) τ := by
  exact check_first_event_first_finish unit_pos accepted coverage
    ⟨start, end_nonneg, continuous, integral_law,
      local_enclosure inlet_pos hull lower_words upper_words trace⟩ prolongs

/-- Checker words for the nonuniform two-cell Rust fixture. The X and Y
velocity words use the rounded hull of the normalized face intervals. -/
def twoCellFixture : FirstEventInput where
  x := ⟨15728640#i64, 0#i64, 33554432#i64, 16777216#i64, 23413609#i64⟩
  y := ⟨8388608#i64, 0#i64, 16777216#i64, (-3756254)#i64, 2097152#i64⟩
  z := ⟨8388608#i64, 0#i64, 16777216#i64, 0#i64, 0#i64⟩
  finish := 24117248#i64
  gate_lower := 5242880#i64
  gate_upper := 11534336#i64
  time_denominator := 16#i64
  earliest_tick := 4#i64
  latest_tick := 9#i64
  horizon_tick := 16#i64

theorem twoCellFixture_velocity_words :
    let d : ℤ := LocalVelocity.scale
    let inlet : ℤ := 16777216
    let command : ℤ := 2097152
    (twoCellFixture.x.velocity_lower.val, twoCellFixture.x.velocity_upper.val) =
      (velocityFloor denominator inlet 0, velocityCeil ((d + 19909166 + 11) * d) inlet 0) ∧
    (twoCellFixture.y.velocity_lower.val, twoCellFixture.y.velocity_upper.val) =
      (velocityFloor ((-17560204 - 12) * d) inlet command, velocityCeil 0 inlet command) ∧
    (twoCellFixture.z.velocity_lower.val, twoCellFixture.z.velocity_upper.val) =
      (velocityFloor 0 inlet 0, velocityCeil 0 inlet 0) := by decide +kernel

theorem twoCellFixture_gate_hit : check_first_event twoCellFixture = .ok (.Ok .GateHit) := by rfl

theorem twoCellFixture_gate_miss :
    check_first_event { twoCellFixture with gate_lower := 10485760#i64, gate_upper := 14680064#i64 } =
      .ok (.Ok .GateMiss) := by rfl

theorem twoCellFixture_ambiguous_gate :
    check_first_event { twoCellFixture with gate_lower := 8388608#i64, gate_upper := 12582912#i64 } =
      .ok (.Err .UncertifiedGate) := by rfl

/-- Omitting the held Y command would leave the same gate uncertified. -/
theorem twoCellFixture_omitted_command :
    check_first_event { twoCellFixture with
      y := { twoCellFixture.y with velocity_lower := (-5853406)#i64, velocity_upper := 0#i64 } } =
      .ok (.Err .UncertifiedGate) := by rfl

end

end Navier.Tunnel.FirstEvent.AffineGateWords

/-- info: 'Navier.Tunnel.FirstEvent.AffineGateWords.first_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.FirstEvent.AffineGateWords.first_finish
