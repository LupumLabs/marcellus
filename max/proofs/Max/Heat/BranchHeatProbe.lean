import Max.Heat.BranchHeatFeasibility
import Max.Heat.BranchHeatProbeInterval
import Max.Heat.SteadyConductanceProbe

/-! # Physical binding for the two-probe branch-heat check -/

namespace Max.BranchHeatProbe

open Aeneas.Std Max.CompactBinary64 Max.RootOrder
open Max.BranchHeatFeasibility (PowerBand Readings gain)
open Max.BranchHeatProbeInterval (CheckTrace OrderedConductances Response check_sound)
open Max.CurrentCertificate (Circuit)
open Max.EnclosureArithmetic (Contains RoundsCorrectly)
open Max.SteadyConductanceProbe (increaseConductance faceHeat_eq_conductance_mul_drop_sq)
open Max.SteadyResistanceUpdate (UnitFaceResponse unitFaceResponse_exists)
open MaxEnclosureArithmeticSource (FloatOps)
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds)

set_option autoImplicit false

variable {cells electrodes faces : ℕ}

/-- All electrical data except the marked conductance are shared. -/
structure ProbeMatch (base probe : Circuit cells electrodes faces) (marked : Fin faces) : Prop where
  tail : probe.tail = base.tail
  head : probe.head = base.head
  electrodes : probe.electrodePotential = base.electrodePotential
  motion : probe.motionalVoltage = base.motionalVoltage
  ports : probe.portInflow = base.portInflow
  unmarked : ∀ f, f ≠ marked → probe.conductance f = base.conductance f

theorem ProbeMatch.eq_increase {base probe : Circuit cells electrodes faces} {marked : Fin faces}
    (matchProbe : ProbeMatch base probe marked)
    (inc : base.conductance marked ≤ probe.conductance marked) :
    probe = increaseConductance base marked (probe.conductance marked - base.conductance marked)
      (sub_nonneg.mpr inc) := by
  have conductance : probe.conductance = fun f => base.conductance f +
      if f = marked then probe.conductance marked - base.conductance marked else 0 := by
    funext f
    by_cases atMark : f = marked
    · subst f
      simp
    · simp [atMark, matchProbe.unmarked f atMark]
  obtain ⟨tail, head, electrodes, motion, ports, _⟩ := matchProbe
  cases base
  cases probe
  simp only [increaseConductance, Circuit.mk.injEq]
  exact ⟨tail, head, conductance, electrodes, motion, ports⟩

/-- One passive drive and two ordered increases of the same stored face conductance. -/
structure Experiment (base first second : Circuit cells electrodes faces) (marked : Fin faces) : Prop where
  firstMatch : ProbeMatch base first marked
  secondMatch : ProbeMatch base second marked
  zeroMotion : ∀ f, base.motionalVoltage f = 0
  zeroPorts : ∀ v, base.portInflow v = 0
  firstLarger : base.conductance marked < first.conductance marked
  secondLarger : first.conductance marked < second.conductance marked

/-- Both probe totals use the original drop and the submitted unit response. -/
theorem Experiment.steady_totals_fit_of_response {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {u : Fin faces → ℚ} (response : UnitFaceResponse base marked u)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂) :
    let U := (base.gradient p marked + base.offset marked) ^ 2
    let P₀ := base.heat (base.replay p)
    let t₁ := first.conductance marked - base.conductance marked
    let t₂ := second.conductance marked - base.conductance marked
    let ρ := (base.conductance marked - u marked) / base.conductance marked ^ 2
    0 ≤ ρ ∧ base.conductance marked * ρ ≤ 1 ∧ P₁ - P₀ = t₁ * U / (1 + t₁ * ρ) ∧
      P₂ - P₀ = t₂ * U / (1 + t₂ * ρ) := by
  intro U P₀ t₁ t₂ ρ
  obtain ⟨nonnegative, bounded, increase⟩ :=
    Max.SteadyConductanceProbe.zeroPort_steadyHeat_increaseConductance_of_response
      base response steady exp.zeroPorts
  have firstIncrease := exp.firstLarger.le
  have secondIncrease := (exp.firstLarger.trans exp.secondLarger).le
  have firstLaw := increase t₁ (sub_nonneg.mpr firstIncrease)
  have secondLaw := increase t₂ (sub_nonneg.mpr secondIncrease)
  rw [← exp.firstMatch.eq_increase firstIncrease] at firstLaw
  rw [← exp.secondMatch.eq_increase secondIncrease] at secondLaw
  have firstEq := first.isSteadyHeat_unique firstHeat firstLaw
  have secondEq := second.isSteadyHeat_unique secondHeat secondLaw
  exact ⟨nonnegative, bounded, by linarith only [firstEq], by linarith only [secondEq]⟩

/-- The two exact increases share the original drop and a bounded compliance. -/
theorem Experiment.steady_totals_fit_bounded {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂) :
    let U := (base.gradient p marked + base.offset marked) ^ 2
    let P₀ := base.heat (base.replay p)
    let t₁ := first.conductance marked - base.conductance marked
    let t₂ := second.conductance marked - base.conductance marked
    ∃ ρ : ℚ, 0 ≤ ρ ∧ base.conductance marked * ρ ≤ 1 ∧ P₁ - P₀ = t₁ * U / (1 + t₁ * ρ) ∧
      P₂ - P₀ = t₂ * U / (1 + t₂ * ρ) := by
  obtain ⟨u, response⟩ := unitFaceResponse_exists base marked
  exact ⟨_, exp.steady_totals_fit_of_response response steady firstHeat secondHeat⟩

/-- The exact heat of each probe equals the response to its actual conductance increase. -/
theorem Experiment.steady_totals_fit {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂) :
    let U := (base.gradient p marked + base.offset marked) ^ 2
    let P₀ := base.heat (base.replay p)
    let t₁ := first.conductance marked - base.conductance marked
    let t₂ := second.conductance marked - base.conductance marked
    ∃ ρ : ℚ, 0 ≤ ρ ∧ P₁ - P₀ = t₁ * U / (1 + t₁ * ρ) ∧
      P₂ - P₀ = t₂ * U / (1 + t₂ * ρ) := by
  obtain ⟨ρ, nonneg, _, firstResponse, secondResponse⟩ :=
    exp.steady_totals_fit_bounded steady firstHeat secondHeat
  exact ⟨ρ, nonneg, firstResponse, secondResponse⟩

/-- Normalize both changes using the same stored baseline marked conductance. -/
def Experiment.powerReadings {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    (baseline weaker stronger : PowerBand) : Readings where
  baseline := baseline
  weaker := weaker
  stronger := stronger
  firstChange := (first.conductance marked - base.conductance marked) / base.conductance marked
  secondChange := (second.conductance marked - base.conductance marked) / base.conductance marked
  firstPositive := div_pos (sub_pos.mpr exp.firstLarger) (base.conductance_pos marked)
  ordered := (div_lt_div_iff_of_pos_right (base.conductance_pos marked)).mpr
    (sub_lt_sub_right exp.secondLarger _)

private theorem normalized_response {g t U ρ : ℚ} (hg : 0 < g) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) :
    (g * U) * gain (t / g) (g * ρ) = t * U / (1 + t * ρ) := by
  have positive : 0 < 1 + t * ρ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hρ)
  have product : t / g * (g * ρ) = t * ρ := by field_simp [hg.ne']
  rw [gain, product]
  field_simp [hg.ne', positive.ne']

/-- Certified steady-power bands fit one baseline heat and one normalized compliance. -/
theorem Experiment.shared_baseline_fits {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {baseline weaker stronger : PowerBand}
    (baseTotal : baseline.Contains (base.heat (base.replay p)))
    (firstTotal : weaker.Contains P₁) (secondTotal : stronger.Contains P₂) :
    ∃ a, (exp.powerReadings baseline weaker stronger).Fits
      (base.heat (base.replay p)) (base.faceHeat (base.replay p) marked) a := by
  obtain ⟨ρ, nonneg, bounded, firstResponse, secondResponse⟩ :=
    exp.steady_totals_fit_bounded steady firstHeat secondHeat
  have hg := base.conductance_pos marked
  refine ⟨base.conductance marked * ρ, base.faceHeat_nonneg _ marked, mul_nonneg hg.le nonneg,
    bounded, baseTotal, ?_, ?_⟩
  · dsimp only [Experiment.powerReadings]
    rw [faceHeat_eq_conductance_mul_drop_sq,
      normalized_response hg (sub_nonneg.mpr exp.firstLarger.le) nonneg]
    convert firstTotal using 1
    linarith only [firstResponse]
  · dsimp only [Experiment.powerReadings]
    rw [faceHeat_eq_conductance_mul_drop_sq,
      normalized_response hg (sub_nonneg.mpr (exp.firstLarger.trans exp.secondLarger).le) nonneg]
    convert secondTotal using 1
    linarith only [secondResponse]

/-- The feasibility decision applies to the exact marked heat of the matched experiment. -/
theorem Experiment.feasibility_sound {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {baseline weaker stronger : PowerBand}
    (baseTotal : baseline.Contains (base.heat (base.replay p)))
    (firstTotal : weaker.Contains P₁) (secondTotal : stronger.Contains P₂) (limit : ℚ) :
    match (exp.powerReadings baseline weaker stronger).classify limit with
    | .incompatible => False
    | .atOrBelow => base.faceHeat (base.replay p) marked ≤ limit
    | .above => limit < base.faceHeat (base.replay p) marked
    | .inconclusive => True := by
  obtain ⟨a, fits⟩ :=
    exp.shared_baseline_fits steady firstHeat secondHeat baseTotal firstTotal secondTotal
  have sound := (exp.powerReadings baseline weaker stronger).classify_sound limit
  cases verdict : (exp.powerReadings baseline weaker stronger).classify limit <;>
    simp only [verdict] at sound ⊢
  · exact sound ⟨_, _, a, fits⟩
  · exact sound fits
  · exact sound fits

/-- The returned interval contains the original marked-face heat for every
steady baseline potential. The conductance words bind the trace to this experiment. -/
theorem Experiment.marked_heat_sound {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {p : Fin cells → ℚ} (steady : base.Steady p)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {g₀ g₁ g₂ : U64}
    (baseWord : FiniteWord g₀ ∧ wordValue g₀ = (base.conductance marked : ℝ))
    (firstWord : FiniteWord g₁ ∧ wordValue g₁ = (first.conductance marked : ℝ))
    (secondWord : FiniteWord g₂ ∧ wordValue g₂ = (second.conductance marked : ℝ))
    {p₀ p₁ p₂ out : Bounds}
    (baseTotal : Contains p₀ (base.heat (base.replay p) : ℝ))
    (firstTotal : Contains p₁ (P₁ : ℝ)) (secondTotal : Contains p₂ (P₂ : ℝ))
    {available : Max.HeatFold.Allocation} {float : FloatOps} (correct : RoundsCorrectly float)
    (trace : CheckTrace available float g₀ g₁ g₂ p₀ p₁ p₂ out) :
    Contains out (base.faceHeat (base.replay p) marked : ℝ) := by
  obtain ⟨ρ, rhoNonnegative, firstResponse, secondResponse⟩ := exp.steady_totals_fit steady firstHeat secondHeat
  have ordered : OrderedConductances g₀ g₁ g₂ := by
    refine ⟨baseWord.1, firstWord.1, secondWord.1, ?_, ?_, ?_⟩
    · rw [baseWord.2]
      exact_mod_cast base.conductance_pos marked
    · rw [baseWord.2, firstWord.2]
      exact_mod_cast exp.firstLarger
    · rw [firstWord.2, secondWord.2]
      exact_mod_cast exp.secondLarger
  let drop := base.gradient p marked + base.offset marked
  have model : Response (wordValue g₀) (wordValue g₁) (wordValue g₂)
      (base.heat (base.replay p) : ℝ) (P₁ : ℝ) (P₂ : ℝ) (ρ : ℝ) ((drop ^ 2 : ℚ) : ℝ) := by
    refine ⟨by exact_mod_cast rhoNonnegative, by exact_mod_cast sq_nonneg drop, ?_, ?_⟩
    · rw [baseWord.2, firstWord.2]
      exact_mod_cast firstResponse
    · rw [baseWord.2, secondWord.2]
      exact_mod_cast secondResponse
  have heat := check_sound correct ordered baseTotal firstTotal secondTotal model trace
  rw [baseWord.2, ← Rat.cast_mul] at heat
  simpa only [faceHeat_eq_conductance_mul_drop_sq] using heat

end Max.BranchHeatProbe

/-- info: 'Max.BranchHeatProbe.Experiment.steady_totals_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbe.Experiment.steady_totals_fit

/-- info: 'Max.BranchHeatProbe.Experiment.marked_heat_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbe.Experiment.marked_heat_sound

/-- info: 'Max.BranchHeatProbe.Experiment.feasibility_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbe.Experiment.feasibility_sound
