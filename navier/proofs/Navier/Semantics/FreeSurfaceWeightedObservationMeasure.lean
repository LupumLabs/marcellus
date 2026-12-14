import Navier.Semantics.FreeSurfaceCameraEnergy
import Mathlib.MeasureTheory.Measure.Sub

/-! Finite physical samples with an unchanged original denominator. -/

namespace Navier.Semantics.FreeSurfaceWeightedObservationMeasure

open Set MeasureTheory FreeSurfaceHorizontalRealization FreeSurfaceCamera
open scoped ENNReal

set_option autoImplicit false

noncomputable section

structure Observation (Ω : Type*) [MeasurableSpace Ω] (a b : ℝ) where
  original : Measure Ω
  finite : IsFiniteMeasure original
  positive : 0 < original.real univ
  retained : Measure Ω
  le_original : retained ≤ original
  time : Ω → ℝ
  hit : Ω → Horizontal
  time_measurable : Measurable time
  hit_measurable : Measurable hit
  time_inside : ∀ᵐ z ∂original, time z ∈ Icc a b

namespace Observation
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (o : Observation Ω a b)

instance original_finite : IsFiniteMeasure o.original := o.finite
instance retained_finite : IsFiniteMeasure o.retained :=
  ⟨lt_of_le_of_lt (o.le_original univ) (measure_lt_top o.original univ)⟩

def omitted : Measure Ω := o.original - o.retained

instance omitted_finite : IsFiniteMeasure o.omitted := by unfold omitted; infer_instance

def omission : Observation Ω a b :=
  { o with retained := o.omitted, le_original := Measure.sub_le }

def mass : ℝ := o.original.real univ
def fraction : ℝ := o.retained.real univ / o.mass

theorem mass_pos : 0 < o.mass := o.positive

theorem fraction_nonnegative : 0 ≤ o.fraction := div_nonneg ENNReal.toReal_nonneg o.mass_pos.le

theorem fraction_le_one : o.fraction ≤ 1 := by
  apply (div_le_one o.mass_pos).mpr
  exact ENNReal.toReal_mono (measure_ne_top _ _) (o.le_original univ)

theorem measure_split : o.omitted + o.retained = o.original :=
  Measure.sub_add_cancel_of_le o.le_original

theorem omitted_mass : o.omitted.real univ = o.mass - o.retained.real univ := by
  rw [measureReal_def, omitted, Measure.sub_apply MeasurableSet.univ o.le_original,
    ENNReal.toReal_sub_of_le (o.le_original univ) (measure_ne_top _ _)]
  rfl

theorem omission_fraction : o.omission.fraction = 1 - o.fraction := by
  change o.omitted.real univ / o.mass = 1 - o.retained.real univ / o.mass
  rw [omitted_mass, sub_div, div_self o.mass_pos.ne']

theorem retained_time_inside : ∀ᵐ z ∂o.retained, o.time z ∈ Icc a b :=
  (ae_mono o.le_original) o.time_inside

def full : Observation Ω a b := { o with retained := o.original, le_original := le_rfl }
def empty : Observation Ω a b := { o with retained := 0, le_original := bot_le }
def onSet (covered : Set Ω) : Observation Ω a b :=
  { o with retained := o.original.restrict covered, le_original := Measure.restrict_le_self }

/-- This constructor preserves both measures, maps and original mass literally. -/
def ofCamera (c : Camera Ω a b) (v : Coverage c) : Observation Ω a b where
  original := c.original
  finite := c.finite
  positive := c.positive
  retained := v.retained
  le_original := v.le_original
  time := c.time
  hit := c.hit
  time_measurable := c.time_measurable
  hit_measurable := c.hit_measurable
  time_inside := c.time_inside

theorem ofCamera_identities (c : Camera Ω a b) (v : Coverage c) :
    (ofCamera c v).original = c.original ∧ (ofCamera c v).retained = v.retained ∧
    (ofCamera c v).time = c.time ∧ (ofCamera c v).hit = c.hit ∧
    (ofCamera c v).mass = c.mass ∧ (ofCamera c v).fraction = v.fraction :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Observation
end
end Navier.Semantics.FreeSurfaceWeightedObservationMeasure
