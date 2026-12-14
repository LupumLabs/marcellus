import Navier.Semantics.FreeSurfaceWeightedObservation

/-! Covered and omitted errors preserve the original sample mass and physical labels. -/

namespace Navier.Semantics.FreeSurfaceWeightedObservation

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedSquareBand
open FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfaceWeightedObservationMeasure
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

section Indicator
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (o : Observation Ω a b)

def splitE2 (F G : Ω → SlopeVector) : ℝ :=
  ((∫ z, ‖F z - G z‖ ^ 2 ∂o.retained) + (∫ z, ‖F z‖ ^ 2 ∂o.omitted)) / o.mass

def splitE1 (F G : Ω → SlopeVector) : ℝ :=
  ((∫ z, ‖F z - G z‖ ∂o.retained) + (∫ z, ‖F z‖ ∂o.omitted)) / o.mass

theorem splitE2_eq (F G : Ω → SlopeVector) :
    splitE2 o F G = E2 o (F - G) + E2 o.omission F := by
  simp only [splitE2, E2, Pi.sub_apply, Observation.omission, Observation.mass, add_div]

theorem splitE1_eq (F G : Ω → SlopeVector) :
    splitE1 o F G = E1 o (F - G) + E1 o.omission F := by
  simp only [splitE1, E1, Pi.sub_apply, Observation.omission, Observation.mass, add_div]

def zeroFilled (covered : Set Ω) (F : Ω → SlopeVector) : Ω → SlopeVector := covered.indicator F

def zeroFilledError (covered : Set Ω) (F G : Ω → SlopeVector) : Ω → SlopeVector :=
  F - zeroFilled covered G

def omittedField (covered : Set Ω) (F : Ω → SlopeVector) : Ω → SlopeVector := coveredᶜ.indicator F

theorem E2_indicator (covered : Set Ω) (measurable : MeasurableSet covered) (F : Ω → SlopeVector) :
    E2 o.full (zeroFilled covered F) = E2 (o.onSet covered) F := by
  have identity : (fun z => ‖zeroFilled covered F z‖ ^ 2) =
      covered.indicator (fun z => ‖F z‖ ^ 2) := by
    funext z
    by_cases inside : z ∈ covered <;> simp [zeroFilled, inside]
  unfold E2
  rw [identity, integral_indicator measurable]
  rfl

theorem E1_indicator (covered : Set Ω) (measurable : MeasurableSet covered) (F : Ω → SlopeVector) :
    E1 o.full (zeroFilled covered F) = E1 (o.onSet covered) F := by
  have identity : (fun z => ‖zeroFilled covered F z‖) = covered.indicator (fun z => ‖F z‖) := by
    funext z
    by_cases inside : z ∈ covered <;> simp [zeroFilled, inside]
  unfold E1
  rw [identity, integral_indicator measurable]
  rfl

theorem missing_fraction (covered : Set Ω) (measurable : MeasurableSet covered) :
    (o.onSet coveredᶜ).fraction = 1 - (o.onSet covered).fraction := by
  simp only [Observation.fraction, Observation.onSet, measureReal_restrict_apply_univ,
    measureReal_compl measurable]
  change (o.mass - o.original.real covered) / o.mass = 1 - o.original.real covered / o.mass
  rw [sub_div, div_self o.mass_pos.ne']

theorem E2_zeroFilled_split (covered : Set Ω) (measurable : MeasurableSet covered)
    {F G : Ω → SlopeVector} (hF : MemLp F 2 o.original) (hG : MemLp G 2 o.original) :
    E2 o.full (zeroFilledError covered F G) =
      E2 (o.onSet covered) (F - G) + E2 (o.onSet coveredᶜ) F := by
  have identity : (fun z => ‖zeroFilledError covered F G z‖ ^ 2) =
      covered.indicator (fun z => ‖(F - G) z‖ ^ 2) +
        coveredᶜ.indicator (fun z => ‖F z‖ ^ 2) := by
    funext z
    by_cases inside : z ∈ covered <;> simp [zeroFilledError, zeroFilled, inside]
  have ht := ((memLp_two_iff_integrable_sq_norm (hF.sub hG).1).mp (hF.sub hG)).indicator measurable
  have hf := ((memLp_two_iff_integrable_sq_norm hF.1).mp hF).indicator measurable.compl
  unfold E2
  rw [identity]
  change (∫ z, covered.indicator (fun z => ‖(F - G) z‖ ^ 2) z +
    coveredᶜ.indicator (fun z => ‖F z‖ ^ 2) z ∂o.original) / o.mass =
    (∫ z, ‖(F - G) z‖ ^ 2 ∂o.original.restrict covered) / o.mass +
      (∫ z, ‖F z‖ ^ 2 ∂o.original.restrict coveredᶜ) / o.mass
  rw [integral_add ht hf, integral_indicator measurable, integral_indicator measurable.compl]
  change (_ + _) / o.mass = _ / o.mass + _ / o.mass
  ring

end Indicator

section Solution
variable {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
variable {f : Input p a b} {initial : State p} (solution : Solution f initial)
variable (o : Observation Ω a b) (ordered : a < b)
include ordered

theorem sampleField_sq_bound : ∀ᵐ z ∂o.original,
    ‖sampleField solution o z‖ ^ 2 ≤ tailFactor p 0 * energyBudget f initial := by
  filter_upwards [sampleField_ae solution o] with z hz
  rw [hz]
  exact jointField_sq_bound solution ordered _

theorem E2_omission :
    E2 o.omission (sampleField solution o) ≤
      (1 - o.fraction) * (tailFactor p 0 * energyBudget f initial) := by
  rw [← o.omission_fraction]
  apply E2_le_cap o.omission
    ((sampleField_memLp_original solution o ordered).mono_measure Measure.sub_le)
  exact (ae_mono Measure.sub_le) (sampleField_sq_bound solution o ordered)

theorem E1_omission :
    E1 o.omission (sampleField solution o) ≤
      (1 - o.fraction) * Real.sqrt (tailFactor p 0 * energyBudget f initial) := by
  rw [← o.omission_fraction]
  apply E1_le_cap o.omission
    ((sampleField_memLp_original solution o ordered).mono_measure Measure.sub_le)
  filter_upwards [(ae_mono Measure.sub_le) (sampleField_sq_bound solution o ordered)] with z hz
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hz)).mpr hz

theorem splitE2_tail (R : ℕ) :
    splitE2 o (sampleField solution o) (finiteField solution o R) ≤
      o.fraction * tailFactor p R * energyBudget f initial +
        (1 - o.fraction) * (tailFactor p 0 * energyBudget f initial) := by
  rw [splitE2_eq]
  exact add_le_add (E2_tail solution o ordered R) (E2_omission solution o ordered)

theorem split_cutoff (R : ℕ) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (cutoff : 4 * energyBudget f initial ≤ p.1.surfaceTension * (1 + (R : ℝ) ^ 2) * ε ^ 2) :
    splitE1 o (sampleField solution o) (finiteField solution o R) ≤
      o.fraction * ε + (1 - o.fraction) * Real.sqrt (tailFactor p 0 * energyBudget f initial) ∧
    splitE2 o (sampleField solution o) (finiteField solution o R) ≤
      o.fraction * ε ^ 2 + (1 - o.fraction) * (tailFactor p 0 * energyBudget f initial) := by
  obtain ⟨first, second⟩ := tail_cutoff solution o ordered R ε nonnegative cutoff
  rw [splitE1_eq, splitE2_eq]
  exact ⟨add_le_add first (E1_omission solution o ordered),
    add_le_add second (E2_omission solution o ordered)⟩

theorem E2_omitted (covered : Set Ω) (measurable : MeasurableSet covered) :
    E2 o.full (omittedField covered (sampleField solution o)) ≤
      (1 - (o.onSet covered).fraction) * (tailFactor p 0 * energyBudget f initial) := by
  rw [omittedField, ← zeroFilled, E2_indicator o _ measurable.compl, ← missing_fraction o covered measurable]
  apply E2_le_cap (o.onSet coveredᶜ)
    ((sampleField_memLp_original solution o ordered).mono_measure Measure.restrict_le_self)
  exact (ae_mono Measure.restrict_le_self) (sampleField_sq_bound solution o ordered)

theorem E1_omitted (covered : Set Ω) (measurable : MeasurableSet covered) :
    E1 o.full (omittedField covered (sampleField solution o)) ≤
      (1 - (o.onSet covered).fraction) * Real.sqrt (tailFactor p 0 * energyBudget f initial) := by
  rw [omittedField, ← zeroFilled, E1_indicator o _ measurable.compl, ← missing_fraction o covered measurable]
  apply E1_le_cap (o.onSet coveredᶜ)
    ((sampleField_memLp_original solution o ordered).mono_measure Measure.restrict_le_self)
  filter_upwards [(ae_mono Measure.restrict_le_self) (sampleField_sq_bound solution o ordered)] with z hz
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hz)).mpr hz

theorem zeroFilledError_memLp (covered : Set Ω) (measurable : MeasurableSet covered) (R : ℕ) :
    MemLp (zeroFilledError covered (sampleField solution o) (finiteField solution o R)) 2 o.original :=
  (sampleField_memLp_original solution o ordered).sub
    ((finiteField_memLp solution o.full ordered R).indicator measurable)

theorem E2_zeroFilled_head (covered : Set Ω) (measurable : MeasurableSet covered) (R : ℕ) :
    E2 o.full (zeroFilledError covered (sampleField solution o) (finiteField solution o R)) ≤
      (o.onSet covered).fraction * tailFactor p R * energyBudget f initial +
        (1 - (o.onSet covered).fraction) * (tailFactor p 0 * energyBudget f initial) := by
  have hf : MemLp (finiteField solution o R) 2 o.original :=
    finiteField_memLp solution o.full ordered R
  rw [E2_zeroFilled_split o covered measurable
    (sampleField_memLp_original solution o ordered) hf]
  have tail := E2_tail solution (o.onSet covered) ordered R
  have omitted := E2_omitted solution o ordered covered measurable
  rw [omittedField, ← zeroFilled, E2_indicator o _ measurable.compl] at omitted
  exact add_le_add tail omitted

end Solution
end
end Navier.Semantics.FreeSurfaceWeightedObservation
