import Max.Heat.BranchHeatPhysicalCut
import Max.Heat.BranchHeatProbe
import Max.Heat.BranchHeatProjection
import Mathlib.Data.Fin.Tuple.Basic

/-! The quadratic constraints for one matched passive circuit experiment. -/

namespace Max.BranchHeatProjection

open Aeneas.Std
open Max.BranchHeatPhysicalCut
open Max.CompactBinary64 (valueUnits)
open Max.CurrentCertificate (Circuit)
open Max.RootOrder (wordValue)
open Max.SteadyConductanceProbe (conductanceEdit conductanceEdit_drop)
open Max.SteadyResistanceUpdate (UnitFaceResponse)
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds)

set_option autoImplicit false

variable {cells electrodes faces : ℕ} {c : Circuit cells electrodes faces}
  {e : Fin faces} {u : Fin faces → ℚ}

/-- At steady state with zero motion and zero ideal-port inflow and electrode
levels in `[0, V]`, the marked drop occupies at most the span left by its
normalized compliance. A mathematical replacement can approach zero conductance. -/
theorem abs_drop_le_remaining_span {p : Fin cells → ℚ} {V : ℚ}
    (response : UnitFaceResponse c e u) (voltagePositive : 0 < V) (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (boundary : ∀ v, 0 ≤ c.electrodePotential v ∧ c.electrodePotential v ≤ V) :
    |c.gradient p e + c.offset e| ≤ V * (1 - c.conductance e * compliance c e u) := by
  let rho := compliance c e u
  let g := c.conductance e
  let d := |c.gradient p e + c.offset e|
  change d ≤ V * (1 - g * rho)
  by_contra! exceeds
  let slack := d - V * (1 - g * rho)
  have slackPositive : 0 < slack := sub_pos.mpr exceeds
  have rhoNonneg := compliance_nonneg response
  have factorPositive : 0 < 2 * (1 + V * rho) := by positivity
  let replacement := slack / (2 * (1 + V * rho))
  have replacementPositive : 0 < replacement := div_pos slackPositive factorPositive
  let edit := conductanceEdit c e replacement replacementPositive
  obtain ⟨q, editedSteady⟩ := edit.steady_exists steady
  obtain ⟨marginPositive, drop⟩ := conductanceEdit_drop c replacementPositive response steady editedSteady
  change 0 < 1 + (replacement - g) * rho at marginPositive
  change (1 + (replacement - g) * rho) * (edit.circuit.gradient q e + edit.circuit.offset e) =
    c.gradient p e + c.offset e at drop
  have editedBound := steady_abs_drop_le (c := edit.circuit) (e := e)
    voltagePositive.le editedSteady noMotion noPorts boundary
  have absDrop : (1 + (replacement - g) * rho) * |edit.circuit.gradient q e + edit.circuit.offset e| = d := by
    rw [← abs_of_pos marginPositive, ← abs_mul, drop]
  have bound := mul_le_mul_of_nonneg_left editedBound marginPositive.le
  rw [absDrop] at bound
  have debit : slack ≤ replacement * (V * rho) := by
    dsimp only [slack]
    linarith only [bound]
  have paid : replacement * (2 * (1 + V * rho)) = slack :=
    div_mul_cancel₀ _ factorPositive.ne'
  have extra : 0 < replacement * (2 + V * rho) := by positivity
  linarith only [paid, debit, extra]

def circuitScale (c : Circuit cells electrodes faces) (e : Fin faces) (V : ℚ)
    (positive : 0 < V) : HeatScale where
  value := c.conductance e * V ^ 2
  positive := mul_pos (c.conductance_pos e) (pow_pos positive _)

/-- Exact rational interpretation of a finite binary64 word. -/
def exactWord (word : U64) : ℚ := (valueUnits word : ℚ) / 2 ^ 1074

private theorem cast_exactWord (word : U64) : (exactWord word : ℝ) = wordValue word := by
  simp only [exactWord, wordValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

/-- A captured heat interval supplies its exact words as inclusive endpoints. -/
def PowerBand.ofHeatBounds {bounds : Bounds} {power : ℚ}
    (sound : Max.EnclosureArithmetic.Contains bounds (power : ℝ)) : PowerBand where
  lower := exactWord bounds.lower
  upper := exactWord bounds.upper
  endpoints := .closed
  ordered := by
    change exactWord bounds.lower ≤ exactWord bounds.upper
    have realOrder := sound.lower_le.trans sound.le_upper
    rw [← cast_exactWord, ← cast_exactWord] at realOrder
    exact_mod_cast realOrder

theorem PowerBand.ofHeatBounds_contains {bounds : Bounds} {power : ℚ}
    (sound : Max.EnclosureArithmetic.Contains bounds (power : ℝ)) :
    (PowerBand.ofHeatBounds sound).Contains power := by
  change exactWord bounds.lower ≤ power ∧ power ≤ exactWord bounds.upper
  have lower := sound.lower_le
  have upper := sound.le_upper
  rw [← cast_exactWord] at lower upper
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

end Max.BranchHeatProjection

namespace Max.BranchHeatProbe

open Max.BranchHeatPhysicalCut
open Max.BranchHeatProjection
open Max.CurrentCertificate (Circuit)
open Max.SteadyConductanceProbe (faceHeat_eq_conductance_mul_drop_sq)
open Max.SteadyResistanceUpdate (unitFaceResponse_exists)
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds)

set_option autoImplicit false

variable {cells electrodes faces : ℕ} {base first second : Circuit cells electrodes faces}
  {marked : Fin faces}

/-- Both normalized edits are computed from the same original conductance. -/
def Experiment.projectionReadings (exp : Experiment base first second marked)
    (baseline weaker stronger : PowerBand) : Readings 2 := by
  let firstChange := (first.conductance marked - base.conductance marked) / base.conductance marked
  let secondChange := (second.conductance marked - base.conductance marked) / base.conductance marked
  have firstPositive : 0 < firstChange := div_pos (sub_pos.mpr exp.firstLarger) (base.conductance_pos marked)
  have secondPositive : 0 < secondChange :=
    div_pos (sub_pos.mpr (exp.firstLarger.trans exp.secondLarger)) (base.conductance_pos marked)
  refine ⟨![⟨0, neg_lt_zero.mpr zero_lt_one, baseline⟩,
    ⟨firstChange, (neg_lt_zero.mpr zero_lt_one).trans firstPositive, weaker⟩,
    ⟨secondChange, (neg_lt_zero.mpr zero_lt_one).trans secondPositive, stronger⟩], rfl, ?_⟩
  intro i
  fin_cases i
  · exact firstPositive.ne'
  · exact secondPositive.ne'

/-- A matched zero-motion, zero-port experiment with a positive two-level
drive gives a feasible point in the strict physical domain when the marked
face has distinct endpoints and at least one free cell. -/
theorem Experiment.projected_heat_fits (exp : Experiment base first second marked)
    {V : ℚ} (voltagePositive : 0 < V)
    (levels : ∀ v, base.electrodePotential v = 0 ∨ base.electrodePotential v = V)
    (distinct : base.tail marked ≠ base.head marked)
    (freeEndpoint : ∃ v, base.tail marked = .cell v ∨ base.head marked = .cell v)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {baseline weaker stronger : PowerBand}
    (baseTotal : baseline.Contains (base.heat (base.replay p)))
    (firstTotal : weaker.Contains P₁) (secondTotal : stronger.Contains P₂) :
    let scale := circuitScale base marked V voltagePositive
    ∃ point, (exp.projectionReadings baseline weaker stronger).Projected scale point ∧
      point.heat scale = base.faceHeat (base.replay p) marked := by
  intro scale
  obtain ⟨u, response⟩ := unitFaceResponse_exists base marked
  let g := base.conductance marked
  let rho := compliance base marked u
  let drop := base.gradient p marked + base.offset marked
  let b := base.heat (base.replay p)
  let readings := exp.projectionReadings baseline weaker stronger
  have boundary (v : Fin electrodes) : 0 ≤ base.electrodePotential v ∧ base.electrodePotential v ≤ V := by
    rcases levels v with h | h <;> simp only [h, le_refl, voltagePositive.le, and_self]
  let point : Coordinates := {
    compliance := g * rho
    drop := |drop| / V
    compliancePositive := mul_pos (base.conductance_pos _) (compliance_pos_of_free_endpoint response distinct freeEndpoint)
    dropNonnegative := div_nonneg (abs_nonneg _) voltagePositive.le
    sumLeOne := by
      have span := abs_drop_le_remaining_span response voltagePositive steady exp.zeroMotion exp.zeroPorts boundary
      have divided : |drop| / V ≤ 1 - g * rho := (div_le_iff₀ voltagePositive).mpr (by
        simpa only [mul_comm V] using span)
      linarith only [divided] }
  have heat : point.heat scale = g * drop ^ 2 := by
    change g * V ^ 2 * (|drop| / V) ^ 2 = g * drop ^ 2
    field_simp [voltagePositive.ne']
    rw [sq_abs]
  refine ⟨point, (readings.projected_iff scale point).mpr ⟨b, ?_, ?_⟩,
    heat.trans (faceHeat_eq_conductance_mul_drop_sq base p marked).symm⟩
  · apply (div_le_iff₀ point.compliancePositive).mpr
    change g * V ^ 2 * (|drop| / V) * (1 - |drop| / V) ≤ b * (g * rho)
    rw [mul_comm b]
    exact twoLevel_normalized_cut response voltagePositive steady exp.zeroMotion exp.zeroPorts levels
  · obtain ⟨_, _, firstResponse, secondResponse⟩ := exp.steady_totals_fit_of_response response steady firstHeat secondHeat
    change P₁ - b = (first.conductance marked - g) * drop ^ 2 /
      (1 + (first.conductance marked - g) * rho) at firstResponse
    change P₂ - b = (second.conductance marked - g) * drop ^ 2 /
      (1 + (second.conductance marked - g) * rho) at secondResponse
    have rise (r : Reading) : point.rise scale r =
        (g * r.change) * drop ^ 2 / (1 + (g * r.change) * rho) := by
      rw [Coordinates.rise, heat]
      change g * drop ^ 2 * r.change / (1 + g * rho * r.change) =
        g * r.change * drop ^ 2 / (1 + g * r.change * rho)
      rw [mul_right_comm g rho r.change, mul_right_comm g (drop ^ 2) r.change]
    intro i
    fin_cases i
    · change baseline.Contains (b + point.rise scale (readings.record 0))
      rw [rise, readings.baseline, mul_zero, zero_mul, zero_div, add_zero]
      exact baseTotal
    · change weaker.Contains (b + point.rise scale (readings.record 1))
      have calibrated : g * (readings.record 1).change = first.conductance marked - g := by
        change g * ((first.conductance marked - g) / g) = first.conductance marked - g
        exact mul_div_cancel₀ _ (base.conductance_pos marked).ne'
      rw [rise, calibrated]
      convert firstTotal using 1
      linarith only [firstResponse]
    · change stronger.Contains (b + point.rise scale (readings.record 2))
      have calibrated : g * (readings.record 2).change = second.conductance marked - g := by
        change g * ((second.conductance marked - g) / g) = second.conductance marked - g
        exact mul_div_cancel₀ _ (base.conductance_pos marked).ne'
      rw [rise, calibrated]
      convert secondTotal using 1
      linarith only [secondResponse]

/-- The exact endpoint words of the three certified totals supply inclusive
bands for the strict two-level projection. -/
theorem Experiment.projected_heat_fits_words (exp : Experiment base first second marked)
    {V : ℚ} (voltagePositive : 0 < V)
    (levels : ∀ v, base.electrodePotential v = 0 ∨ base.electrodePotential v = V)
    (distinct : base.tail marked ≠ base.head marked)
    (freeEndpoint : ∃ v, base.tail marked = .cell v ∨ base.head marked = .cell v)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {p₀ p₁ p₂ : Bounds}
    (baseTotal : Max.EnclosureArithmetic.Contains p₀ (base.heat (base.replay p) : ℝ))
    (firstTotal : Max.EnclosureArithmetic.Contains p₁ (P₁ : ℝ))
    (secondTotal : Max.EnclosureArithmetic.Contains p₂ (P₂ : ℝ)) :
    let scale := circuitScale base marked V voltagePositive
    let readings := exp.projectionReadings (PowerBand.ofHeatBounds baseTotal)
      (PowerBand.ofHeatBounds firstTotal) (PowerBand.ofHeatBounds secondTotal)
    ∃ point, readings.Projected scale point ∧ point.heat scale = base.faceHeat (base.replay p) marked :=
  exp.projected_heat_fits voltagePositive levels distinct freeEndpoint steady firstHeat secondHeat
    (PowerBand.ofHeatBounds_contains baseTotal) (PowerBand.ofHeatBounds_contains firstTotal)
    (PowerBand.ofHeatBounds_contains secondTotal)

end Max.BranchHeatProbe

/-- info: 'Max.BranchHeatProbe.Experiment.projected_heat_fits_words' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbe.Experiment.projected_heat_fits_words
