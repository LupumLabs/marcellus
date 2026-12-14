import Navier.Semantics.FreeSurfaceWeightedObservationMeasure

/-! Original-mass response comparisons with complete stable/charged accounting.

These are semantic implications, not a ray or visibility checker. A physical
interpretation must establish the response inequalities on every retained cell,
including primary hits, reflected paths, emitter support and uncertainty. A
future source checker must additionally establish the finite decomposition and
its input identity. No density, transversality or geometric admission is inferred
from a mass bound. Failed or unprocessed cells can only contribute charged mass.
-/

namespace Navier.Semantics.FreeSurfaceVisibilityCoverage

open Set Filter MeasureTheory FreeSurfaceWeightedObservationMeasure
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}

/-- Both endpoints use the full original measure and denominator. -/
def output (o : Observation Ω a b) (response : Ω → ℝ) : ℝ :=
  (∫ z, response z ∂o.original) / o.mass

theorem output_retention_invariant (o : Observation Ω a b) (response : Ω → ℝ) :
    output o.full response = output o response ∧
      output o.empty response = output o response := ⟨rfl, rfl⟩

/-- Bounded measurable responses are integrable even for singular acquisition. -/
theorem integrable_of_range {μ : Measure Ω} [IsFiniteMeasure μ] {response : Ω → ℝ}
    {lower upper : ℝ} (measurable : AEStronglyMeasurable response μ)
    (bounds : ∀ᵐ z ∂μ, lower ≤ response z ∧ response z ≤ upper) :
    Integrable response μ := by
  apply (integrable_const (|lower| + |upper|)).mono' measurable
  filter_upwards [bounds] with z hz
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le lower, abs_nonneg upper],
    by linarith [le_abs_self upper, abs_nonneg lower]⟩

theorem difference_le_oscillation {μ : Measure Ω} {first second : Ω → ℝ}
    {lower upper : ℝ}
    (firstBounds : ∀ᵐ z ∂μ, lower ≤ first z ∧ first z ≤ upper)
    (secondBounds : ∀ᵐ z ∂μ, lower ≤ second z ∧ second z ≤ upper) :
    ∀ᵐ z ∂μ, |second z - first z| ≤ upper - lower := by
  filter_upwards [firstBounds, secondBounds] with z hfirst hsecond
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem output_difference_le_integral (o : Observation Ω a b) {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) :
    |output o second - output o first| ≤
      (∫ z, |second z - first z| ∂o.original) / o.mass := by
  unfold output
  rw [← sub_div, ← integral_sub secondIntegrable firstIntegrable, abs_div,
    abs_of_pos o.mass_pos]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs o.mass_pos.le

/-- The global range remains available when no cell can be retained. -/
theorem output_oscillation_bound (o : Observation Ω a b) {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation : ℝ}
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation) :
    |output o second - output o first| ≤ oscillation := by
  have bound := integral_mono_ae (secondIntegrable.sub firstIntegrable).abs
    (integrable_const oscillation) bounded
  have normalized := div_le_div_of_nonneg_right bound o.mass_pos.le
  rw [integral_const, smul_eq_mul] at normalized
  have cancel : o.original.real univ * oscillation / o.mass = oscillation := by
    change o.mass * oscillation / o.mass = oscillation
    field_simp [o.mass_pos.ne']
  rw [cancel] at normalized
  exact (output_difference_le_integral o firstIntegrable secondIntegrable).trans normalized

/-- Retained response control and omitted original mass are separate evidence. -/
theorem retained_omitted_bound (o : Observation Ω a b) {first second error : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation common charged : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation)
    (errorIntegrable : Integrable error o.retained)
    (retainedBound : ∀ᵐ z ∂o.retained, |second z - first z| ≤ error z)
    (commonBound : (∫ z, error z ∂o.retained) ≤ common)
    (chargedBound : o.omitted.real univ ≤ charged) :
    |output o second - output o first| ≤ (common + oscillation * charged) / o.mass := by
  have integrable : Integrable (fun z => |second z - first z|) o.original :=
    (secondIntegrable.sub firstIntegrable).abs
  have retained := integrable.mono_measure o.le_original
  have omitted := integrable.mono_measure (show o.omitted ≤ o.original from Measure.sub_le)
  have stable := (integral_mono_ae retained errorIntegrable retainedBound).trans commonBound
  have failed := integral_mono_ae omitted (integrable_const oscillation)
    ((ae_mono (show o.omitted ≤ o.original from Measure.sub_le)) bounded)
  rw [integral_const, smul_eq_mul] at failed
  have failedBound : (∫ z, |second z - first z| ∂o.omitted) ≤ oscillation * charged := by
    calc
      _ ≤ o.omitted.real univ * oscillation := failed
      _ ≤ charged * oscillation := mul_le_mul_of_nonneg_right chargedBound oscillationNonnegative
      _ = oscillation * charged := mul_comm _ _
  have split : (∫ z, |second z - first z| ∂o.original) =
      (∫ z, |second z - first z| ∂o.omitted) +
        (∫ z, |second z - first z| ∂o.retained) := by
    rw [← o.measure_split, integral_add_measure omitted retained]
  have numerator : (∫ z, |second z - first z| ∂o.original) ≤ common + oscillation * charged := by
    rw [split]
    linarith
  exact (output_difference_le_integral o firstIntegrable secondIntegrable).trans
    (div_le_div_of_nonneg_right numerator o.mass_pos.le)

/-- A lower enclosure changes the denominator only after a nonnegative numerator
has been established. It never replaces the original acquisition by survivors. -/
theorem lower_denominator_bound (o : Observation Ω a b) {first second : Ω → ℝ}
    {numerator lowerMass : ℝ} (nonnegative : 0 ≤ numerator)
    (positive : 0 < lowerMass) (lower : lowerMass ≤ o.mass)
    (bound : |output o second - output o first| ≤ numerator / o.mass) :
    |output o second - output o first| ≤ numerator / lowerMass :=
  bound.trans (div_le_div_of_nonneg_left nonnegative positive lower)

theorem retained_omitted_lower_bound (o : Observation Ω a b) {first second error : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation common charged lowerMass : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation) (commonNonnegative : 0 ≤ common)
    (chargedNonnegative : 0 ≤ charged) (positive : 0 < lowerMass) (lower : lowerMass ≤ o.mass)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation)
    (errorIntegrable : Integrable error o.retained)
    (retainedBound : ∀ᵐ z ∂o.retained, |second z - first z| ≤ error z)
    (commonBound : (∫ z, error z ∂o.retained) ≤ common)
    (chargedBound : o.omitted.real univ ≤ charged) :
    |output o second - output o first| ≤ (common + oscillation * charged) / lowerMass := by
  exact lower_denominator_bound o
    (add_nonneg commonNonnegative (mul_nonneg oscillationNonnegative chargedNonnegative)) positive lower
    (retained_omitted_bound o firstIntegrable secondIntegrable oscillationNonnegative bounded
      errorIntegrable retainedBound commonBound chargedBound)

/-- Exact finite decomposition of the original measure. A checked geometric cell
cover must later establish this identity, including boundaries and atomic labels.
Using submeasures also permits fractional retention without a density hypothesis. -/
structure FiniteCover (o : Observation Ω a b) (n : ℕ) where
  cell : Fin n → Measure Ω
  complete : (∑ i, cell i) = o.original

namespace FiniteCover
variable {o : Observation Ω a b} {n : ℕ} (cover : FiniteCover o n)

theorem cell_le_original (i : Fin n) : cover.cell i ≤ o.original := by
  rw [← cover.complete]
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)

instance cell_finite (i : Fin n) : IsFiniteMeasure (cover.cell i) :=
  ⟨lt_of_le_of_lt (cover.cell_le_original i univ) (measure_lt_top o.original univ)⟩

def retainedOmitted (o : Observation Ω a b) : FiniteCover o 2 where
  cell := fun i => if i = 0 then o.retained else o.omitted
  complete := by simpa [Fin.sum_univ_two, add_comm] using o.measure_split

/-- Stable cells carry genuine almost-everywhere response bounds and integrable
envelopes. Charged cells assert only their original mass bound. No classification
or common response law is obtained merely by setting the stable bit. -/
structure Evidence (first second : Ω → ℝ) where
  stable : Fin n → Bool
  error : Fin n → Ω → ℝ
  common : Fin n → ℝ
  common_nonnegative : ∀ i, 0 ≤ common i
  charged : Fin n → ℝ
  charged_nonnegative : ∀ i, 0 ≤ charged i
  error_integrable : ∀ i, stable i = true → Integrable (error i) (cover.cell i)
  response_bound : ∀ i, stable i = true →
    ∀ᵐ z ∂cover.cell i, |second z - first z| ≤ error i z
  common_bound : ∀ i, stable i = true → (∫ z, error i z ∂cover.cell i) ≤ common i
  charged_bound : ∀ i, stable i = false → (cover.cell i).real univ ≤ charged i

namespace Evidence
variable {cover} {first second : Ω → ℝ} (evidence : cover.Evidence first second)

def commonNumerator : ℝ := ∑ i, if evidence.stable i then evidence.common i else 0
def chargedMass : ℝ := ∑ i, if evidence.stable i then 0 else evidence.charged i

theorem common_nonneg : 0 ≤ evidence.commonNumerator := by
  apply Finset.sum_nonneg
  intro i _
  cases evidence.stable i <;> simp [evidence.common_nonnegative]

theorem charged_nonneg : 0 ≤ evidence.chargedMass := by
  apply Finset.sum_nonneg
  intro i _
  cases evidence.stable i <;> simp [evidence.charged_nonnegative]

theorem integral_bound (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation) :
    (∫ z, |second z - first z| ∂o.original) ≤
      evidence.commonNumerator + oscillation * evidence.chargedMass := by
  have integrable : Integrable (fun z => |second z - first z|) o.original :=
    (secondIntegrable.sub firstIntegrable).abs
  have localIntegrable (i : Fin n) := integrable.mono_measure (cover.cell_le_original i)
  have each (i : Fin n) : (∫ z, |second z - first z| ∂cover.cell i) ≤
      (if evidence.stable i then evidence.common i else 0) +
        oscillation * (if evidence.stable i then 0 else evidence.charged i) := by
    cases status : evidence.stable i with
    | true =>
      simp
      exact (integral_mono_ae (localIntegrable i) (evidence.error_integrable i status)
        (evidence.response_bound i status)).trans (evidence.common_bound i status)
    | false =>
      simp
      have bound := integral_mono_ae (localIntegrable i) (integrable_const oscillation)
        ((ae_mono (cover.cell_le_original i)) bounded)
      rw [integral_const, smul_eq_mul] at bound
      calc
        _ ≤ (cover.cell i).real univ * oscillation := bound
        _ ≤ evidence.charged i * oscillation := mul_le_mul_of_nonneg_right
          (evidence.charged_bound i status) oscillationNonnegative
        _ = oscillation * evidence.charged i := mul_comm _ _
  calc
    (∫ z, |second z - first z| ∂o.original) =
        ∑ i, ∫ z, |second z - first z| ∂cover.cell i := by
      rw [← cover.complete]
      exact integral_finsetSum_measure (fun i _ => localIntegrable i)
    _ ≤ ∑ i, ((if evidence.stable i then evidence.common i else 0) +
        oscillation * (if evidence.stable i then 0 else evidence.charged i)) :=
      Finset.sum_le_sum (fun i _ => each i)
    _ = evidence.commonNumerator + oscillation * evidence.chargedMass := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

theorem output_bound (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation) :
    |output o second - output o first| ≤
      min oscillation ((evidence.commonNumerator + oscillation * evidence.chargedMass) / o.mass) := by
  apply le_min (output_oscillation_bound o firstIntegrable secondIntegrable bounded)
  exact (output_difference_le_integral o firstIntegrable secondIntegrable).trans
    (div_le_div_of_nonneg_right
      (evidence.integral_bound firstIntegrable secondIntegrable oscillationNonnegative bounded)
      o.mass_pos.le)

theorem output_lower_bound (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation lowerMass : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation) (positive : 0 < lowerMass)
    (lower : lowerMass ≤ o.mass)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation) :
    |output o second - output o first| ≤
      min oscillation ((evidence.commonNumerator + oscillation * evidence.chargedMass) / lowerMass) := by
  have bound := evidence.output_bound firstIntegrable secondIntegrable oscillationNonnegative bounded
  exact le_min (bound.trans (min_le_left _ _))
    (lower_denominator_bound o
      (add_nonneg evidence.common_nonneg (mul_nonneg oscillationNonnegative evidence.charged_nonneg))
      positive lower (bound.trans (min_le_right _ _)))

end Evidence
end FiniteCover

/-- This predicate specifies strict semantic acceptance, not checked execution. -/
def Accepts (common oscillation charged lowerMass tolerance : ℝ) : Prop :=
  0 < lowerMass ∧ (common + oscillation * charged) / lowerMass < tolerance

theorem tolerance_equality_refusal (common oscillation charged lowerMass : ℝ) :
    ¬ Accepts common oscillation charged lowerMass
      ((common + oscillation * charged) / lowerMass) := by
  simp [Accepts]

theorem finite_strict_acceptance (o : Observation Ω a b) {n : ℕ} (cover : FiniteCover o n)
    {first second : Ω → ℝ} (evidence : cover.Evidence first second)
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation lowerMass tolerance : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation) (lower : lowerMass ≤ o.mass)
    (bounded : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation)
    (accepted : Accepts evidence.commonNumerator oscillation evidence.chargedMass lowerMass tolerance) :
    |output o second - output o first| < tolerance := by
  have bound := evidence.output_lower_bound firstIntegrable secondIntegrable
    oscillationNonnegative accepted.1 lower bounded
  exact (bound.trans (min_le_right _ _)).trans_lt accepted.2

/-- Uniform per-state certificates may use different decompositions and stable
cells. This proves a bound for each state; it does not construct one small union
of charged sets or one shared retained region for the whole family. -/
theorem family_output_bound {Θ : Type*} (o : Observation Ω a b) {n : ℕ}
    {first : Ω → ℝ} {second : Θ → Ω → ℝ} (cover : Θ → FiniteCover o n)
    (evidence : ∀ θ, (cover θ).Evidence first (second θ))
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : ∀ θ, Integrable (second θ) o.original) {oscillation numerator : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation)
    (bounded : ∀ θ, ∀ᵐ z ∂o.original, |second θ z - first z| ≤ oscillation)
    (uniformBudget : ∀ θ,
      (evidence θ).commonNumerator + oscillation * (evidence θ).chargedMass ≤ numerator) :
    ∀ θ, |output o (second θ) - output o first| ≤ numerator / o.mass := by
  intro θ
  have bound := (evidence θ).output_bound firstIntegrable (secondIntegrable θ)
    oscillationNonnegative (bounded θ)
  exact (bound.trans (min_le_right _ _)).trans
    (div_le_div_of_nonneg_right (uniformBudget θ) o.mass_pos.le)

end
end Navier.Semantics.FreeSurfaceVisibilityCoverage
