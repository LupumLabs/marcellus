import Navier.TractionCap.StationaryFamilyAnchors
import Navier.Semantics.TractionCapStationaryFamilies
import Navier.Semantics.TractionCapStationaryFootprint

/-! A closed four-family interpretation of the remaining eight actual source
anchors. Exact source words select one fixed candidate, pressure, actual-area
Cartesian load and complete cap. The work and footprint share Moments.area.
Physical graph/trace interpretation, e=2Z, stationary balance, kinetic/trace/Korn
and gravitational coercivity, and initial admission remain explicit premises.
The two initial-budget constructors assert no physical compatibility.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Work
open Navier.TractionCap.StationaryFamilyAnchors
open Navier.Semantics.TractionCapBoundary Navier.Semantics.TractionCapWork
open Navier.Semantics.TractionCapStationaryFamilies
open Navier.Semantics.TractionCapStationaryMoments Navier.Semantics.TractionCapStationaryFootprint
open Navier.Semantics.TractionCapStationary (maxSlope maxSlope_pos)
open MeasureTheory Set

namespace Navier.TractionCap.StationaryFamilyInterpretation

set_option autoImplicit false

noncomputable section

def input : Family → InitialBudget → StationaryWitness
  | .transverseShear, .zero => transverseShearZeroInput
  | .transverseShear, .positive => transverseShearPositiveInput
  | .mixedSigned, .zero => mixedSignedZeroInput
  | .mixedSigned, .positive => mixedSignedPositiveInput
  | .upwardNormal, .zero => upwardNormalZeroInput
  | .upwardNormal, .positive => upwardNormalPositiveInput
  | .upwardMixed, .zero => upwardMixedZeroInput
  | .upwardMixed, .positive => upwardMixedPositiveInput

def publishedHeight : Family → InitialBudget → ℝ
  | .transverseShear, .zero => 59489 / 1000000000
  | .transverseShear, .positive => 60538 / 1000000000
  | .mixedSigned, .zero => 69656 / 1000000000
  | .mixedSigned, .positive => 70651 / 1000000000
  | .upwardNormal, .zero => 21090 / 1000000000
  | .upwardNormal, .positive => 22560 / 1000000000
  | .upwardMixed, .zero => 76378 / 1000000000
  | .upwardMixed, .positive => 77343 / 1000000000

/-- Exact original source words, including unreduced zero initial radius. -/
structure WordIdentity (family : Family) (initial : InitialBudget) (w : StationaryWitness) : Prop where
  parameters : w.«parameters» = Navier.TractionCap.SignedNormalAnchors.zeroInput.«parameters»
  initial_radius : w.initial_radius = (match initial with
    | .zero => ⟨0#u64, 10000#u64⟩ | .positive => ⟨1#u64, 10000#u64⟩)
  initial_power : w.initial_power = (match initial with
    | .zero => ⟨1#u64, 1000000000000000#u64⟩
    | .positive => ⟨4641588834#u64, 1000000000000000#u64⟩)
  korn : w.korn = ⟨3#u64, 1#u64⟩
  defect_cap : w.defect_cap = (match family with
    | .transverseShear => ⟨177#u64, 250000#u64⟩
    | .mixedSigned => ⟨829#u64, 1000000#u64⟩
    | .upwardNormal => ⟨251#u64, 1000000#u64⟩
    | .upwardMixed => ⟨909#u64, 1000000#u64⟩)
  cap_forcing : w.cap_forcing = ⟨(match family with
    | .transverseShear => 131257817909#u64 | .mixedSigned => 161989504588#u64
    | .upwardNormal => 32934099895#u64 | .upwardMixed => 183160862852#u64),
      1000000000000000#u64⟩
  horizon : w.horizon = ⟨3#u64, 2#u64⟩
  radius_upper : w.radius_upper = ⟨(match family, initial with
    | .transverseShear, .zero => 1662119824049#u64
    | .transverseShear, .positive => 1691422316807#u64
    | .mixedSigned, .zero => 1946182675331#u64
    | .mixedSigned, .positive => 1973999229626#u64
    | .upwardNormal, .zero => 589254344413#u64
    | .upwardNormal, .positive => 630308279579#u64
    | .upwardMixed, .zero => 2133992824941#u64
    | .upwardMixed, .positive => 2160975514774#u64
    ), 1000000000000000#u64⟩
  observation_norm_squared : w.observation_norm_squared = ⟨3141593#u64, 250000#u64⟩
  height_upper : w.height_upper = ⟨(match family, initial with
    | .transverseShear, .zero => 59488467573#u64
    | .transverseShear, .positive => 60537224928#u64
    | .mixedSigned, .zero => 69655281946#u64
    | .mixedSigned, .positive => 70650856491#u64
    | .upwardNormal, .zero => 21089838081#u64
    | .upwardNormal, .positive => 22559188037#u64
    | .upwardMixed, .zero => 76377142689#u64
    | .upwardMixed, .positive => 77342872623#u64
    ), 1000000000000000#u64⟩
  tolerance : w.tolerance = ⟨1#u64, 10000#u64⟩

theorem input_words (family : Family) (initial : InitialBudget) :
    WordIdentity family initial (input family initial) := by
  cases family <;> cases initial <;> constructor <;> rfl

theorem source_success (family : Family) (initial : InitialBudget) :
    free_surface.traction_cap.check_stationary (input family initial) =
      ok (.Ok ⟨input family initial, .BelowTolerance⟩) := by
  cases family <;> cases initial <;> first
    | exact transverse_shear_zero_source_success
    | exact transverse_shear_positive_source_success
    | exact mixed_signed_zero_source_success
    | exact mixed_signed_positive_source_success
    | exact upward_normal_zero_source_success
    | exact upward_normal_positive_source_success
    | exact upward_mixed_zero_source_success
    | exact upward_mixed_positive_source_success

theorem defect_cap_value (family : Family) (initial : InitialBudget) :
    ratioValue (input family initial).defect_cap = defectCap family := by
  rw [(input_words family initial).defect_cap]
  cases family <;> norm_num [ratioValue, defectCap]

theorem observation_norm_value (family : Family) (initial : InitialBudget) :
    ratioValue (input family initial).observation_norm_squared = observationNormSquared := by
  rw [(input_words family initial).observation_norm_squared]
  norm_num [ratioValue, observationNormSquared]

theorem published_height (family : Family) (initial : InitialBudget) :
    ratioValue (input family initial).height_upper ≤ publishedHeight family initial := by
  cases family <;> cases initial <;> first
    | exact transverse_shear_zero_published_height
    | exact transverse_shear_positive_published_height
    | exact mixed_signed_zero_published_height
    | exact mixed_signed_positive_published_height
    | exact upward_normal_zero_published_height
    | exact upward_normal_positive_published_height
    | exact upward_mixed_zero_published_height
    | exact upward_mixed_positive_published_height

theorem complete_cap (family : Family) (initial : InitialBudget) :
    (∫ x, capSquared maxSlope (restoring family x - pressure family x) (load family x) ∂area) ≤
      ratioValue (input family initial).defect_cap ^ 2 := by
  rw [defect_cap_value]
  exact Navier.Semantics.TractionCapStationaryFamilies.complete_cap family

structure BoundaryPremises (family : Family) (initial : InitialBudget) (W Tn : ℝ → ℝ)
    (height : ℝ → Point → ℝ) (slope : ℝ → Point → Horizontal)
    (vTop : ℝ → Point → Cartesian) : Prop where
  admitted : ∀ t ∈ Ioo 0 (ratioValue (input family initial).horizon),
    ∀ᵐ x ∂area, ‖slope t x‖ ≤ maxSlope
  boundary_mem : ∀ t ∈ Ioo 0 (ratioValue (input family initial).horizon),
    MemLp (fun x => stationaryBoundary (restoring family x) (pressure family x) (load family x)
      (height t x) (slope t x)) 2 area
  top_mem : ∀ t ∈ Ioo 0 (ratioValue (input family initial).horizon), MemLp (vTop t) 2 area
  work_eq : ∀ t ∈ Ioo 0 (ratioValue (input family initial).horizon), W t =
    ∫ x, inner ℝ (stationaryBoundary (restoring family x) (pressure family x) (load family x)
      (height t x) (slope t x)) (vTop t x) ∂area
  top_norm_eq : ∀ t, ∀ ht : t ∈ Ioo 0 (ratioValue (input family initial).horizon),
    Tn t = ‖(top_mem t ht).toLp (vTop t)‖

theorem BoundaryPremises.work_bound
    {family : Family} {initial : InitialBudget} {W Tn : ℝ → ℝ}
    {height : ℝ → Point → ℝ} {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (boundary : BoundaryPremises family initial W Tn height slope vTop) :
    ∀ t ∈ Ioo 0 (ratioValue (input family initial).horizon),
      |W t| ≤ ratioValue (input family initial).defect_cap * Tn t := by
  intro t ht
  rw [boundary.work_eq t ht, boundary.top_norm_eq t ht]
  exact stationary_boundary_work_le maxSlope_pos.le (ratio_nonneg _)
    (restoring family) (pressure family) (load family)
    (cap_integrable family) (complete_cap family initial) (height t) (slope t)
    (boundary.admitted t ht) (vTop t) (boundary.boundary_mem t ht) (boundary.top_mem t ht)

theorem BoundaryPremises.toEvolutionPremises
    {family : Family} {initial : InitialBudget} {e edot D W V Vz Eps Tn : ℝ → ℝ}
    {height : ℝ → Point → ℝ} {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (boundary : BoundaryPremises family initial W Tn height slope vTop)
    (premises : WorkPremises (input family initial) e edot D W)
    (norms : TraceKornPremises (input family initial) e D V Vz Eps Tn) :
    EvolutionPremises (input family initial) e edot := by
  exact premises.toEvolutionPremises_of_trace_korn
    ⟨input family initial, .BelowTolerance⟩ (source_success family initial) norms boundary.work_bound

theorem radius_bound (family : Family) (initial : InitialBudget)
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises (input family initial) e edot D W)
    (norms : TraceKornPremises (input family initial) e D V Vz Eps Tn)
    (boundary : BoundaryPremises family initial W Tn height slope vTop) :
    Real.sqrt (e (ratioValue (input family initial).horizon)) ≤
      ratioValue (input family initial).radius_upper := by
  exact checked_radius_bound_of_stationary_boundary (input family initial)
    ⟨input family initial, .BelowTolerance⟩ (source_success family initial) area maxSlope_pos.le
    (restoring family) (pressure family) (load family) (cap_integrable family)
    (complete_cap family initial) height slope boundary.admitted vTop boundary.boundary_mem
    boundary.top_mem premises norms boundary.work_eq boundary.top_norm_eq

/-- The family fixes the reference: flat for shear, the same cosine for the other three. -/
def heightError (family : Family) (initial : InitialBudget) (height : ℝ → Point → ℝ) : Point → ℝ :=
  fun x => height (ratioValue (input family initial).horizon) x - candidate family x

theorem observation_energy (family : Family) (initial : InitialBudget)
    {e : ℝ → ℝ} (height : ℝ → Point → ℝ)
    (error_mem : MemLp (heightError family initial height) 2 area)
    (height_coercivity : ratioValue (input family initial).«parameters».density *
      ratioValue (input family initial).«parameters».gravity *
        (∫ x, heightError family initial height x ^ 2 ∂area) ≤
          e (ratioValue (input family initial).horizon)) :
    observation (heightError family initial height) ^ 2 *
      ratioValue (input family initial).«parameters».density *
        ratioValue (input family initial).«parameters».gravity ≤
          ratioValue (input family initial).observation_norm_squared *
            e (ratioValue (input family initial).horizon) := by
  rw [observation_norm_value]
  exact observation_energy_bound (heightError family initial height) error_mem
    (ratio_nonneg _) (ratio_nonneg _) height_coercivity

theorem height_bound (family : Family) (initial : InitialBudget)
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises (input family initial) e edot D W)
    (norms : TraceKornPremises (input family initial) e D V Vz Eps Tn)
    (boundary : BoundaryPremises family initial W Tn height slope vTop)
    (error_mem : MemLp (heightError family initial height) 2 area)
    (height_coercivity : ratioValue (input family initial).«parameters».density *
      ratioValue (input family initial).«parameters».gravity *
        (∫ x, heightError family initial height x ^ 2 ∂area) ≤
          e (ratioValue (input family initial).horizon)) :
    |observation (heightError family initial height)| ≤ ratioValue (input family initial).height_upper := by
  exact checked_height_bound (input family initial) ⟨input family initial, .BelowTolerance⟩
    (source_success family initial) (boundary.toEvolutionPremises premises norms)
    (observation_energy family initial height error_mem height_coercivity)

theorem strict_accuracy (family : Family) (initial : InitialBudget)
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises (input family initial) e edot D W)
    (norms : TraceKornPremises (input family initial) e D V Vz Eps Tn)
    (boundary : BoundaryPremises family initial W Tn height slope vTop)
    (error_mem : MemLp (heightError family initial height) 2 area)
    (height_coercivity : ratioValue (input family initial).«parameters».density *
      ratioValue (input family initial).«parameters».gravity *
        (∫ x, heightError family initial height x ^ 2 ∂area) ≤
          e (ratioValue (input family initial).horizon)) :
    |observation (heightError family initial height)| < ratioValue (input family initial).tolerance := by
  exact checked_strict_accuracy (input family initial) ⟨input family initial, .BelowTolerance⟩
    (source_success family initial) rfl (boundary.toEvolutionPremises premises norms)
    (observation_energy family initial height error_mem height_coercivity)

theorem published_height_bound (family : Family) (initial : InitialBudget)
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises (input family initial) e edot D W)
    (norms : TraceKornPremises (input family initial) e D V Vz Eps Tn)
    (boundary : BoundaryPremises family initial W Tn height slope vTop)
    (error_mem : MemLp (heightError family initial height) 2 area)
    (height_coercivity : ratioValue (input family initial).«parameters».density *
      ratioValue (input family initial).«parameters».gravity *
        (∫ x, heightError family initial height x ^ 2 ∂area) ≤
          e (ratioValue (input family initial).horizon)) :
    |Real.pi⁻¹ * ∫ x in disk, heightError family initial height x| ≤ publishedHeight family initial := by
  rw [← observation_eq_physical_average]
  exact (height_bound family initial premises norms boundary error_mem height_coercivity).trans
    (published_height family initial)

/-- This source reference distinction is essential despite shared scalar parameters. -/
theorem flat_shear_error_reference (initial : InitialBudget) (height : ℝ → Point → ℝ) :
    heightError .transverseShear initial height =
      height (ratioValue (input .transverseShear initial).horizon) := by
  funext x
  simp only [heightError, candidate, sub_zero]

theorem cosine_error_reference (family : Family) (initial : InitialBudget)
    (not_shear : family ≠ .transverseShear) (height : ℝ → Point → ℝ) :
    heightError family initial height = fun x =>
      height (ratioValue (input family initial).horizon) x -
        Navier.Semantics.TractionCapStationary.candidate x := by
  cases family
  · exact False.elim (not_shear rfl)
  · rfl
  · rfl
  · rfl

end

end Navier.TractionCap.StationaryFamilyInterpretation

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.input
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.publishedHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.publishedHeight
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.input_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.input_words
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.source_success
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.published_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.published_height
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.complete_cap
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.radius_bound
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.heightError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.heightError
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.observation_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.observation_energy
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.height_bound
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.strict_accuracy
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.published_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.published_height_bound
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.flat_shear_error_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.flat_shear_error_reference
/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.cosine_error_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.cosine_error_reference
