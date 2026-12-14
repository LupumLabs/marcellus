import Max.Heat.BranchHeatProjectionCircuit

/-! Division-free cutoff comparisons on the conductances and captured power words. -/

namespace Max.BranchHeatProjection

set_option autoImplicit false

/-- Both threshold comparisons use the original conductances, the outer probe
endpoints, and a possibly unreduced cutoff numerator and denominator. -/
def CutoffInequalities (g₀ g₁ g₂ lower upper V limit p q : ℚ) : Prop :=
  0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ 0 ≤ limit ∧ lower ≤ upper ∧
    (upper - lower) * ((q - p) * g₀ + p * g₁) * ((q - p) * g₀ + p * g₂) ≤
      limit * (g₂ - g₁) * g₀ * q ^ 2 ∧
    g₀ * V ^ 2 * (q - p) ^ 2 ≤ limit * q ^ 2

private theorem normalized_gap {g₀ g₁ g₂ gap limit p q : ℚ} (hg : 0 < g₀) (hq : 0 < q)
    (bound : gap * ((q - p) * g₀ + p * g₁) * ((q - p) * g₀ + p * g₂) ≤
      limit * (g₂ - g₁) * g₀ * q ^ 2) :
    gap * (1 + p / q * ((g₁ - g₀) / g₀)) * (1 + p / q * ((g₂ - g₀) / g₀)) ≤
      limit * ((g₂ - g₀) / g₀ - (g₁ - g₀) / g₀) := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (mul_pos hg hq))).mp
  calc
    _ = gap * ((q - p) * g₀ + p * g₁) * ((q - p) * g₀ + p * g₂) := by
      field_simp [hg.ne', hq.ne']
      ring
    _ ≤ limit * (g₂ - g₁) * g₀ * q ^ 2 := bound
    _ = _ := by
      field_simp [hg.ne']
      ring

private theorem normalized_cap {g₀ V limit p q : ℚ} (hq : 0 < q)
    (bound : g₀ * V ^ 2 * (q - p) ^ 2 ≤ limit * q ^ 2) :
    g₀ * V ^ 2 * (1 - p / q) ^ 2 ≤ limit := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hq)).mp
  calc
    _ = g₀ * V ^ 2 * (q - p) ^ 2 := by field_simp [hq.ne']
    _ ≤ _ := bound

end Max.BranchHeatProjection

namespace Max.BranchHeatProbe

open Max.BranchHeatProjection
open Max.CurrentCertificate (Circuit)
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds)

set_option autoImplicit false

variable {cells electrodes faces : ℕ} {base first second : Circuit cells electrodes faces}
  {marked : Fin faces}

/-- The raw product checks imply the normalized rational cutoff for the
weaker and stronger readings of this matched experiment. -/
theorem Experiment.checkCut_of_cutoffInequalities (exp : Experiment base first second marked)
    {baseline weaker stronger : PowerBand} {V limit p q : ℚ} (hV : 0 < V)
    (checks : CutoffInequalities (base.conductance marked) (first.conductance marked)
      (second.conductance marked) weaker.lower stronger.upper V limit p q) :
    (exp.projectionReadings baseline weaker stronger).checkCut (circuitScale base marked V hV)
      1 2 (p / q) limit = true := by
  rcases checks with ⟨hp, hpq, hq, hlim, gap, pair, cap⟩
  have hg := base.conductance_pos marked
  simp only [Readings.checkCut, decide_eq_true_eq]
  exact ⟨div_nonneg hp hq.le, (div_le_one hq).mpr hpq, hlim,
    div_nonneg (sub_nonneg.mpr exp.firstLarger.le) hg.le,
    (div_lt_div_iff_of_pos_right hg).mpr (sub_lt_sub_right exp.secondLarger _), gap,
    normalized_gap hg hq pair, normalized_cap hq cap⟩

/-- For three certified runs of one positive two-level passive drive, passing
the comparisons on the captured weaker lower word and stronger upper word
bounds the original steady marked-face heat, including threshold equality. -/
theorem Experiment.marked_heat_le_of_cutoff_words (exp : Experiment base first second marked)
    {V limit p q : ℚ} (hV : 0 < V)
    (levels : ∀ v, base.electrodePotential v = 0 ∨ base.electrodePotential v = V)
    (distinct : base.tail marked ≠ base.head marked)
    (freeEndpoint : ∃ v, base.tail marked = .cell v ∨ base.head marked = .cell v)
    {potential : Fin cells → ℚ} (steady : base.Steady potential)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {b₀ b₁ b₂ : Bounds}
    (baseTotal : Max.EnclosureArithmetic.Contains b₀ (base.heat (base.replay potential) : ℝ))
    (firstTotal : Max.EnclosureArithmetic.Contains b₁ (P₁ : ℝ))
    (secondTotal : Max.EnclosureArithmetic.Contains b₂ (P₂ : ℝ))
    (checks : CutoffInequalities (base.conductance marked) (first.conductance marked)
      (second.conductance marked) (exactWord b₁.lower) (exactWord b₂.upper) V limit p q) :
    base.faceHeat (base.replay potential) marked ≤ limit := by
  obtain ⟨point, fits, heat⟩ := exp.projected_heat_fits_words hV levels distinct freeEndpoint
    steady firstHeat secondHeat baseTotal firstTotal secondTotal
  have checked := exp.checkCut_of_cutoffInequalities (baseline := PowerBand.ofHeatBounds baseTotal)
    (weaker := PowerBand.ofHeatBounds firstTotal) (stronger := PowerBand.ofHeatBounds secondTotal)
    hV checks
  exact heat ▸ Readings.checkCut_sound checked fits

end Max.BranchHeatProbe

/-- info: 'Max.BranchHeatProbe.Experiment.marked_heat_le_of_cutoff_words' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbe.Experiment.marked_heat_le_of_cutoff_words
