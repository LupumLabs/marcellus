import Navier.TractionCap.Work
import Navier.TractionCap.Acceptance

/-! The two signed-normal coefficient-and-output anchors as actual
emitted stationary-checker calls. All source ratio words are preserved from the
bounded representation preparation; that preparation is not proof authority.

The zero initial radius retains the one-sided energy-continuous initial-limit
convention. It does not establish closed-interval classical compatibility.
Complete-cap adequacy, the same physical target and graph tube, and footprint
observation adequacy remain independent of these arithmetic calls.
-/

open Aeneas Aeneas.Std Result WP NavierTractionCapSource
open Navier.TractionCap.Arithmetic Navier.TractionCap.Numeric Navier.TractionCap.Witness
open Navier.SourceProofs.Inventory

namespace Navier.TractionCap.SignedNormalAnchors

set_option autoImplicit false

noncomputable section

/-- Zero initial comparison; its unreduced zero words and positive outward
initial-power enclosure are intentional. -/
def zeroInput : StationaryWitness :=
  ⟨⟨⟨5#u64, 1#u64⟩, ⟨1000#u64, 1#u64⟩, ⟨1#u64, 1000#u64⟩,
      ⟨981#u64, 100#u64⟩, ⟨9#u64, 125#u64⟩⟩,
    ⟨0#u64, 10000#u64⟩, ⟨1#u64, 1000000000000000#u64⟩,
    ⟨3#u64, 1#u64⟩, ⟨29#u64, 200000#u64⟩,
    ⟨15845459563#u64, 1000000000000000#u64⟩, ⟨3#u64, 2#u64⟩,
    ⟨340405896185#u64, 1000000000000000#u64⟩,
    ⟨3141593#u64, 250000#u64⟩,
    ⟨12183372597#u64, 1000000000000000#u64⟩, ⟨1#u64, 10000#u64⟩⟩

/-- The positive initial comparison changes only its four supplied budget and
output words. It is independent evidence about the physical initial state. -/
def positiveInput : StationaryWitness :=
  { zeroInput with
    initial_radius := ⟨1#u64, 10000#u64⟩
    initial_power := ⟨4641588834#u64, 1000000000000000#u64⟩
    radius_upper := ⟨389135526638#u64, 1000000000000000#u64⟩
    height_upper := ⟨13927441225#u64, 1000000000000000#u64⟩ }

/-- Exact real meanings for every supplied word in these two anchors. The
observation coefficient is a numeric value, without a footprint interpretation. -/
structure Values (w : StationaryWitness) (y0 q radius height : ℝ) : Prop where
  depth : ratioValue w.«parameters».depth = 5
  density : ratioValue w.«parameters».density = 1000
  viscosity : ratioValue w.«parameters».viscosity = 1 / 1000
  gravity : ratioValue w.«parameters».gravity = 981 / 100
  surface_tension : ratioValue w.«parameters».surface_tension = 9 / 125
  initial_radius : ratioValue w.initial_radius = y0
  initial_power : ratioValue w.initial_power = q
  korn : ratioValue w.korn = 3
  defect_cap : ratioValue w.defect_cap = 145 / 1000000
  cap_forcing : ratioValue w.cap_forcing = 15845459563 / 1000000000000000
  horizon : ratioValue w.horizon = 3 / 2
  radius_upper : ratioValue w.radius_upper = radius
  observation_norm_squared : ratioValue w.observation_norm_squared = 3141593 / 250000
  height_upper : ratioValue w.height_upper = height
  tolerance : ratioValue w.tolerance = 1 / 10000

theorem zero_values : Values zeroInput 0 (1 / 1000000000000000)
    (340405896185 / 1000000000000000) (12183372597 / 1000000000000000) := by
  constructor <;> norm_num [zeroInput, ratioValue]

theorem positive_values : Values positiveInput (1 / 10000) (4641588834 / 1000000000000000)
    (389135526638 / 1000000000000000) (13927441225 / 1000000000000000) := by
  constructor <;> norm_num [positiveInput, zeroInput, ratioValue]

private def zero_cross : CrossWitness zeroInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, zeroInput]

private def positive_cross : CrossWitness positiveInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, positiveInput, zeroInput]

private def zero_valid : ValidInput zeroInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, zeroInput]

private def positive_valid : ValidInput positiveInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, positiveInput, zeroInput]

theorem zero_source_success : free_surface.traction_cap.check_stationary zeroInput =
    ok (.Ok ⟨zeroInput, .BelowTolerance⟩) := by
  have same : decision zeroInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq zeroInput zero_valid zero_cross

theorem positive_source_success : free_surface.traction_cap.check_stationary positiveInput =
    ok (.Ok ⟨positiveInput, .BelowTolerance⟩) := by
  have same : decision positiveInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq positiveInput positive_valid positive_cross

theorem zero_polynomial : Polynomial zeroInput :=
  (check_success zeroInput ⟨zeroInput, .BelowTolerance⟩ zero_source_success).2.2.2

theorem positive_polynomial : Polynomial positiveInput :=
  (check_success positiveInput ⟨positiveInput, .BelowTolerance⟩ positive_source_success).2.2.2

/-- The published micrometre decimal is an outward display of this exact
height word; it is not substituted for the checked height. -/
theorem zero_published_height : ratioValue zeroInput.height_upper ≤ (12184 : ℝ) / 1000000000 := by
  rw [zero_values.height_upper]
  norm_num

theorem positive_published_height : ratioValue positiveInput.height_upper ≤ (13928 : ℝ) / 1000000000 := by
  rw [positive_values.height_upper]
  norm_num

end

end Navier.TractionCap.SignedNormalAnchors

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.zeroInput

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positiveInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.positiveInput

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_values

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_values

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_source_success

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_source_success

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_polynomial

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_polynomial

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_published_height

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_published_height
