import Navier.Semantics.FreeSurfaceVisibilityCoverage

/-! Original mass, atomic labels, full switching and strict acceptance controls.
These fixtures exercise the semantic contract, not an optical scene checker. -/

namespace Navier.Semantics.FreeSurfaceVisibilityCoverageRegressions

open Set Filter MeasureTheory FreeSurfaceWeightedObservationMeasure FreeSurfaceVisibilityCoverage
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}

theorem empty_retained_full_charged (o : Observation Ω a b) :
    o.empty.retained = 0 ∧ o.empty.omitted = o.original ∧ o.empty.mass = o.mass := by
  simp [Observation.empty, Observation.omitted, Observation.mass]

theorem empty_retained_range_bound (o : Observation Ω a b) {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation : ℝ}
    (nonnegative : 0 ≤ oscillation)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation) :
    |output o.empty second - output o.empty first| ≤ oscillation := by
  have bound := retained_omitted_bound o.empty firstIntegrable secondIntegrable nonnegative bounded
    (error := fun _ => 0) (integrable_const 0) (by simp [Observation.empty])
    (common := 0) (by simp) (charged := o.mass) (by
      simp [Observation.empty, Observation.omitted, Observation.mass])
  have cancel : (0 + oscillation * o.mass) / o.empty.mass = oscillation := by
    change (0 + oscillation * o.mass) / o.mass = oscillation
    field_simp [o.mass_pos.ne']
    ring
  exact cancel ▸ bound

theorem zero_response_oscillation (o : Observation Ω a b) {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ 0) :
    output o second = output o first := by
  have bound := output_oscillation_bound o firstIntegrable secondIntegrable bounded
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))

theorem strict_tolerance_equality_refusal (common oscillation charged lowerMass : ℝ) :
    ¬ Accepts common oscillation charged lowerMass
      ((common + oscillation * charged) / lowerMass) :=
  tolerance_equality_refusal common oscillation charged lowerMass

local instance : MeasurableSpace Bool := ⊤

/-- Two different labels at one time are two original acquisition atoms. -/
def repeatedLabels : Observation Bool 0 0 where
  original := Measure.dirac false + Measure.dirac true
  finite := inferInstance
  positive := by norm_num [measureReal_def]
  retained := Measure.dirac false + Measure.dirac true
  le_original := le_rfl
  time := fun _ => 0
  hit := fun _ => 0
  time_measurable := measurable_const
  hit_measurable := measurable_const
  time_inside := Eventually.of_forall (fun _ => by simp)

theorem repeated_labels_mass : repeatedLabels.mass = 2 := by
  norm_num [repeatedLabels, Observation.mass, measureReal_def]

theorem repeated_labels_output (response : Bool → ℝ) :
    output repeatedLabels response = (response false + response true) / 2 := by
  have first : Integrable response (Measure.dirac false) := integrable_dirac (by finiteness)
  have second : Integrable response (Measure.dirac true) := integrable_dirac (by finiteness)
  unfold output
  rw [repeated_labels_mass]
  change (∫ z, response z ∂(Measure.dirac false + Measure.dirac true)) / 2 = _
  rw [integral_add_measure first second]
  simp

def switched : Bool → ℝ := fun label => if label then 0 else 1

theorem repeated_labels_remain_distinct :
    repeatedLabels.time false = repeatedLabels.time true ∧
      output repeatedLabels switched = 1 / 2 := by
  constructor
  · rfl
  · rw [repeated_labels_output]
    norm_num [switched]

def labeledCover : FiniteCover repeatedLabels 2 where
  cell := fun i => if i = 0 then Measure.dirac false else Measure.dirac true
  complete := by simp [Fin.sum_univ_two, repeatedLabels]

/-- The changed atom is charged; the unchanged atom has a zero error envelope. -/
def labeledEvidence : labeledCover.Evidence (fun _ => 0) switched where
  stable := fun i => decide (i = 1)
  error := fun _ _ => 0
  common := fun _ => 0
  common_nonnegative := fun _ => le_rfl
  charged := fun _ => 1
  charged_nonnegative := fun _ => by norm_num
  error_integrable := fun _ _ => integrable_const 0
  response_bound := by
    intro i stable
    fin_cases i <;> simp [labeledCover, switched] at stable ⊢
  common_bound := fun _ _ => by simp
  charged_bound := by
    intro i charged
    fin_cases i <;> simp [labeledCover] at charged ⊢

theorem finite_stable_charged_accounting :
    labeledEvidence.commonNumerator = 0 ∧ labeledEvidence.chargedMass = 1 ∧
      |output repeatedLabels switched - output repeatedLabels (fun _ => 0)| ≤ 1 / 2 := by
  have first : Integrable (fun _ : Bool => (0 : ℝ)) repeatedLabels.original := integrable_const 0
  have second : Integrable switched repeatedLabels.original := by
    apply integrable_of_range (lower := 0) (upper := 1)
    · exact (measurable_of_countable switched).aestronglyMeasurable
    · exact Eventually.of_forall (fun label => by cases label <;> norm_num [switched])
  have bound := labeledEvidence.output_bound first second (oscillation := 1) (by norm_num)
    (Eventually.of_forall (fun label => by cases label <;> norm_num [switched]))
  have common : labeledEvidence.commonNumerator = 0 := by
    simp [FiniteCover.Evidence.commonNumerator, labeledEvidence]
  have charged : labeledEvidence.chargedMass = 1 := by
    norm_num [FiniteCover.Evidence.chargedMass, Fin.sum_univ_two, labeledEvidence]
  refine ⟨common, charged, ?_⟩
  simpa [common, charged, repeated_labels_mass] using bound.trans (min_le_right _ _)

theorem full_mass_switching_zero_smooth :
    (∫ _ : Bool, (0 : ℝ) ∂repeatedLabels.empty.retained) = 0 ∧
      repeatedLabels.empty.omitted.real univ = repeatedLabels.mass ∧
      |output repeatedLabels.empty (fun _ => 1) - output repeatedLabels.empty (fun _ => 0)| = 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [Observation.empty, Observation.omitted, Observation.mass]
  · change |output repeatedLabels (fun _ => 1) - output repeatedLabels (fun _ => 0)| = 1
    rw [repeated_labels_output, repeated_labels_output]
    norm_num

end
end Navier.Semantics.FreeSurfaceVisibilityCoverageRegressions
