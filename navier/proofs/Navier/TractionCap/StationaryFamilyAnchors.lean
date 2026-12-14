import Navier.TractionCap.SignedNormalAnchors

/-! The remaining eight exact stationary-family witnesses. Source ratio words and distinct
outward enclosures are preserved. Every emitted call uses shared Acceptance;
no analytic family, initial compatibility or footprint premise follows from it.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.SignedNormalAnchors

namespace Navier.TractionCap.StationaryFamilyAnchors

set_option autoImplicit false

noncomputable section

/-- The two supplied initial comparisons; neither constructor proves physical compatibility. -/
inductive InitialBudget where
  | zero
  | positive

private def row (G : RawRatio) (forcing radius height : Std.U64) (initial : InitialBudget) :
    StationaryWitness :=
  { zeroInput with
    initial_radius := match initial with | .zero => zeroInput.initial_radius | .positive => ⟨1#u64, 10000#u64⟩
    initial_power := match initial with | .zero => zeroInput.initial_power | .positive => ⟨4641588834#u64, 1000000000000000#u64⟩
    defect_cap := G
    cap_forcing := ⟨forcing, 1000000000000000#u64⟩
    radius_upper := ⟨radius, 1000000000000000#u64⟩
    height_upper := ⟨height, 1000000000000000#u64⟩ }

structure Values (w : StationaryWitness) (G forcing y0 q radius height : ℝ) : Prop where
  depth : ratioValue w.«parameters».depth = 5
  density : ratioValue w.«parameters».density = 1000
  viscosity : ratioValue w.«parameters».viscosity = 1 / 1000
  gravity : ratioValue w.«parameters».gravity = 981 / 100
  surface_tension : ratioValue w.«parameters».surface_tension = 9 / 125
  initial_radius : ratioValue w.initial_radius = y0
  initial_power : ratioValue w.initial_power = q
  korn : ratioValue w.korn = 3
  defect_cap : ratioValue w.defect_cap = G
  cap_forcing : ratioValue w.cap_forcing = forcing
  horizon : ratioValue w.horizon = 3 / 2
  radius_upper : ratioValue w.radius_upper = radius
  observation_norm_squared : ratioValue w.observation_norm_squared = 3141593 / 250000
  height_upper : ratioValue w.height_upper = height
  tolerance : ratioValue w.tolerance = 1 / 10000

def transverseShearZeroInput : StationaryWitness :=
  row ⟨177#u64, 250000#u64⟩ 131257817909#u64 1662119824049#u64 59488467573#u64 .zero

theorem transverse_shear_zero_values : Values transverseShearZeroInput (708 / 1000000)
    (131257817909 / 1000000000000000) (0)
    (1 / 1000000000000000)
    (1662119824049 / 1000000000000000) (59488467573 / 1000000000000000) := by
  constructor <;> norm_num [transverseShearZeroInput, row, zeroInput, ratioValue]

private def transverse_shear_zero_valid : ValidInput transverseShearZeroInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, transverseShearZeroInput, row, zeroInput]

private def transverse_shear_zero_cross : CrossWitness transverseShearZeroInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, transverseShearZeroInput, row, zeroInput]

theorem transverse_shear_zero_source_success : free_surface.traction_cap.check_stationary transverseShearZeroInput =
    ok (.Ok ⟨transverseShearZeroInput, .BelowTolerance⟩) := by
  have same : decision transverseShearZeroInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq transverseShearZeroInput transverse_shear_zero_valid transverse_shear_zero_cross

theorem transverse_shear_zero_published_height : ratioValue transverseShearZeroInput.height_upper ≤ (59489 : ℝ) / 1000000000 := by
  rw [transverse_shear_zero_values.height_upper]
  norm_num

def transverseShearPositiveInput : StationaryWitness :=
  row ⟨177#u64, 250000#u64⟩ 131257817909#u64 1691422316807#u64 60537224928#u64 .positive

theorem transverse_shear_positive_values : Values transverseShearPositiveInput (708 / 1000000)
    (131257817909 / 1000000000000000) (1 / 10000)
    (4641588834 / 1000000000000000)
    (1691422316807 / 1000000000000000) (60537224928 / 1000000000000000) := by
  constructor <;> norm_num [transverseShearPositiveInput, row, zeroInput, ratioValue]

private def transverse_shear_positive_valid : ValidInput transverseShearPositiveInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, transverseShearPositiveInput, row, zeroInput]

private def transverse_shear_positive_cross : CrossWitness transverseShearPositiveInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, transverseShearPositiveInput, row, zeroInput]

theorem transverse_shear_positive_source_success : free_surface.traction_cap.check_stationary transverseShearPositiveInput =
    ok (.Ok ⟨transverseShearPositiveInput, .BelowTolerance⟩) := by
  have same : decision transverseShearPositiveInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq transverseShearPositiveInput transverse_shear_positive_valid transverse_shear_positive_cross

theorem transverse_shear_positive_published_height : ratioValue transverseShearPositiveInput.height_upper ≤ (60538 : ℝ) / 1000000000 := by
  rw [transverse_shear_positive_values.height_upper]
  norm_num

def mixedSignedZeroInput : StationaryWitness :=
  row ⟨829#u64, 1000000#u64⟩ 161989504588#u64 1946182675331#u64 69655281946#u64 .zero

theorem mixed_signed_zero_values : Values mixedSignedZeroInput (829 / 1000000)
    (161989504588 / 1000000000000000) (0)
    (1 / 1000000000000000)
    (1946182675331 / 1000000000000000) (69655281946 / 1000000000000000) := by
  constructor <;> norm_num [mixedSignedZeroInput, row, zeroInput, ratioValue]

private def mixed_signed_zero_valid : ValidInput mixedSignedZeroInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, mixedSignedZeroInput, row, zeroInput]

private def mixed_signed_zero_cross : CrossWitness mixedSignedZeroInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, mixedSignedZeroInput, row, zeroInput]

theorem mixed_signed_zero_source_success : free_surface.traction_cap.check_stationary mixedSignedZeroInput =
    ok (.Ok ⟨mixedSignedZeroInput, .BelowTolerance⟩) := by
  have same : decision mixedSignedZeroInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq mixedSignedZeroInput mixed_signed_zero_valid mixed_signed_zero_cross

theorem mixed_signed_zero_published_height : ratioValue mixedSignedZeroInput.height_upper ≤ (69656 : ℝ) / 1000000000 := by
  rw [mixed_signed_zero_values.height_upper]
  norm_num

def mixedSignedPositiveInput : StationaryWitness :=
  row ⟨829#u64, 1000000#u64⟩ 161989504588#u64 1973999229626#u64 70650856491#u64 .positive

theorem mixed_signed_positive_values : Values mixedSignedPositiveInput (829 / 1000000)
    (161989504588 / 1000000000000000) (1 / 10000)
    (4641588834 / 1000000000000000)
    (1973999229626 / 1000000000000000) (70650856491 / 1000000000000000) := by
  constructor <;> norm_num [mixedSignedPositiveInput, row, zeroInput, ratioValue]

private def mixed_signed_positive_valid : ValidInput mixedSignedPositiveInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, mixedSignedPositiveInput, row, zeroInput]

private def mixed_signed_positive_cross : CrossWitness mixedSignedPositiveInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, mixedSignedPositiveInput, row, zeroInput]

theorem mixed_signed_positive_source_success : free_surface.traction_cap.check_stationary mixedSignedPositiveInput =
    ok (.Ok ⟨mixedSignedPositiveInput, .BelowTolerance⟩) := by
  have same : decision mixedSignedPositiveInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq mixedSignedPositiveInput mixed_signed_positive_valid mixed_signed_positive_cross

theorem mixed_signed_positive_published_height : ratioValue mixedSignedPositiveInput.height_upper ≤ (70651 : ℝ) / 1000000000 := by
  rw [mixed_signed_positive_values.height_upper]
  norm_num

def upwardNormalZeroInput : StationaryWitness :=
  row ⟨251#u64, 1000000#u64⟩ 32934099895#u64 589254344413#u64 21089838081#u64 .zero

theorem upward_normal_zero_values : Values upwardNormalZeroInput (251 / 1000000)
    (32934099895 / 1000000000000000) (0)
    (1 / 1000000000000000)
    (589254344413 / 1000000000000000) (21089838081 / 1000000000000000) := by
  constructor <;> norm_num [upwardNormalZeroInput, row, zeroInput, ratioValue]

private def upward_normal_zero_valid : ValidInput upwardNormalZeroInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, upwardNormalZeroInput, row, zeroInput]

private def upward_normal_zero_cross : CrossWitness upwardNormalZeroInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, upwardNormalZeroInput, row, zeroInput]

theorem upward_normal_zero_source_success : free_surface.traction_cap.check_stationary upwardNormalZeroInput =
    ok (.Ok ⟨upwardNormalZeroInput, .BelowTolerance⟩) := by
  have same : decision upwardNormalZeroInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq upwardNormalZeroInput upward_normal_zero_valid upward_normal_zero_cross

theorem upward_normal_zero_published_height : ratioValue upwardNormalZeroInput.height_upper ≤ (21090 : ℝ) / 1000000000 := by
  rw [upward_normal_zero_values.height_upper]
  norm_num

def upwardNormalPositiveInput : StationaryWitness :=
  row ⟨251#u64, 1000000#u64⟩ 32934099895#u64 630308279579#u64 22559188037#u64 .positive

theorem upward_normal_positive_values : Values upwardNormalPositiveInput (251 / 1000000)
    (32934099895 / 1000000000000000) (1 / 10000)
    (4641588834 / 1000000000000000)
    (630308279579 / 1000000000000000) (22559188037 / 1000000000000000) := by
  constructor <;> norm_num [upwardNormalPositiveInput, row, zeroInput, ratioValue]

private def upward_normal_positive_valid : ValidInput upwardNormalPositiveInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, upwardNormalPositiveInput, row, zeroInput]

private def upward_normal_positive_cross : CrossWitness upwardNormalPositiveInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, upwardNormalPositiveInput, row, zeroInput]

theorem upward_normal_positive_source_success : free_surface.traction_cap.check_stationary upwardNormalPositiveInput =
    ok (.Ok ⟨upwardNormalPositiveInput, .BelowTolerance⟩) := by
  have same : decision upwardNormalPositiveInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq upwardNormalPositiveInput upward_normal_positive_valid upward_normal_positive_cross

theorem upward_normal_positive_published_height : ratioValue upwardNormalPositiveInput.height_upper ≤ (22560 : ℝ) / 1000000000 := by
  rw [upward_normal_positive_values.height_upper]
  norm_num

def upwardMixedZeroInput : StationaryWitness :=
  row ⟨909#u64, 1000000#u64⟩ 183160862852#u64 2133992824941#u64 76377142689#u64 .zero

theorem upward_mixed_zero_values : Values upwardMixedZeroInput (909 / 1000000)
    (183160862852 / 1000000000000000) (0)
    (1 / 1000000000000000)
    (2133992824941 / 1000000000000000) (76377142689 / 1000000000000000) := by
  constructor <;> norm_num [upwardMixedZeroInput, row, zeroInput, ratioValue]

private def upward_mixed_zero_valid : ValidInput upwardMixedZeroInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, upwardMixedZeroInput, row, zeroInput]

private def upward_mixed_zero_cross : CrossWitness upwardMixedZeroInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, upwardMixedZeroInput, row, zeroInput]

theorem upward_mixed_zero_source_success : free_surface.traction_cap.check_stationary upwardMixedZeroInput =
    ok (.Ok ⟨upwardMixedZeroInput, .BelowTolerance⟩) := by
  have same : decision upwardMixedZeroInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq upwardMixedZeroInput upward_mixed_zero_valid upward_mixed_zero_cross

theorem upward_mixed_zero_published_height : ratioValue upwardMixedZeroInput.height_upper ≤ (76378 : ℝ) / 1000000000 := by
  rw [upward_mixed_zero_values.height_upper]
  norm_num

def upwardMixedPositiveInput : StationaryWitness :=
  row ⟨909#u64, 1000000#u64⟩ 183160862852#u64 2160975514774#u64 77342872623#u64 .positive

theorem upward_mixed_positive_values : Values upwardMixedPositiveInput (909 / 1000000)
    (183160862852 / 1000000000000000) (1 / 10000)
    (4641588834 / 1000000000000000)
    (2160975514774 / 1000000000000000) (77342872623 / 1000000000000000) := by
  constructor <;> norm_num [upwardMixedPositiveInput, row, zeroInput, ratioValue]

private def upward_mixed_positive_valid : ValidInput upwardMixedPositiveInput := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, upwardMixedPositiveInput, row, zeroInput]

private def upward_mixed_positive_cross : CrossWitness upwardMixedPositiveInput := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross, upwardMixedPositiveInput, row, zeroInput]

theorem upward_mixed_positive_source_success : free_surface.traction_cap.check_stationary upwardMixedPositiveInput =
    ok (.Ok ⟨upwardMixedPositiveInput, .BelowTolerance⟩) := by
  have same : decision upwardMixedPositiveInput = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq upwardMixedPositiveInput upward_mixed_positive_valid upward_mixed_positive_cross

theorem upward_mixed_positive_published_height : ratioValue upwardMixedPositiveInput.height_upper ≤ (77343 : ℝ) / 1000000000 := by
  rw [upward_mixed_positive_values.height_upper]
  norm_num

end

end Navier.TractionCap.StationaryFamilyAnchors

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_published_height
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_values
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success
/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_published_height
