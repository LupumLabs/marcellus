import Max.Heat.BranchHeatCutoff
import Max.Generated.BranchHeatCutoffSource
import Mathlib.Tactic.FinCases

/-! A low-compliance divider with two coincident binary64 probe bands. -/

namespace Max.BranchHeatProjection.CutoffAudit

open Aeneas.Std
open Max.BranchHeatPhysicalCut (compliance)
open Max.BranchHeatProbe (Experiment)
open Max.CompactBinary64 (FiniteWord)
open Max.CurrentCertificate (Circuit)
open Max.EnclosureArithmetic (Contains)
open Max.RootOrder (wordValue)
open Max.SteadyResistanceUpdate (UnitFaceResponse unitFaceResponse_of_check unitResponse)
open MaxBranchHeatCutoffSource.heat.branch_probe
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds)

set_option autoImplicit false

private def bypass : ℚ := 2 ^ 54

/-- Two independent dividers share the unit drive. Face zero feeds cell zero.
The second cell contributes the same bypass power in all three runs. -/
private def divider (g : ℚ) (hg : 0 < g) : Circuit 2 2 4 where
  tail := ![.electrode 0, .cell 0, .electrode 0, .cell 1]
  head := ![.cell 0, .electrode 1, .cell 1, .electrode 1]
  conductance := ![g, 9, 2 * bypass, 2 * bypass]
  conductance_pos := by
    intro f
    fin_cases f
    · exact hg
    · exact (by decide +kernel : (0 : ℚ) < 9)
    all_goals exact (by decide +kernel : 0 < 2 * bypass)
  electrodePotential := ![1, 0]
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

private def base := divider 3 (by decide +kernel)
private def weaker := divider 9 (by decide +kernel)
private def stronger := divider 39 (by decide +kernel)
private def potential (x : ℚ) : Fin 2 → ℚ := ![x, 1/2]

private theorem matched : Experiment base weaker stronger 0 := by
  refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel⟩
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro f hf
    fin_cases f <;> first | rfl | exact (hf rfl).elim

private theorem baseline_steady : base.Steady (potential (1/4)) :=
  (base.checkFeasible_iff _).mp (by decide +kernel)

/-- The exact network attains the marked heat and compliance, and its three
steady totals fall strictly inside the respective acquired bands. -/
theorem divider_replay :
    base.heat (base.replay (potential (1/4))) = bypass + 9/4 ∧
    weaker.IsSteadyHeat (bypass + 9/2) ∧ stronger.IsSteadyHeat (bypass + 117/16) ∧
    base.faceHeat (base.replay (potential (1/4))) 0 = 27/16 ∧
    let u := unitResponse base 0 (potential (1/4)) (potential (1/2))
    UnitFaceResponse base 0 u ∧ base.conductance 0 * compliance base 0 u = 1/4 := by
  refine ⟨by decide +kernel,
    ⟨potential (1/2), (weaker.checkFeasible_iff _).mp (by decide +kernel), by decide +kernel⟩,
    ⟨potential (13/16), (stronger.checkFeasible_iff _).mp (by decide +kernel), by decide +kernel⟩,
    by decide +kernel, unitFaceResponse_of_check base 0 (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩

private def baseBand : Bounds := ⟨0x4350000000000000#u64, 0x4350000000000001#u64⟩
private def probeBand : Bounds := ⟨0x4350000000000001#u64, 0x4350000000000002#u64⟩

/-- The raw endpoint words represent the offsets 0, 4, and 8 above the bypass. -/
theorem captured_words :
    exactWord baseBand.lower = bypass ∧ exactWord baseBand.upper = bypass + 4 ∧
    exactWord probeBand.lower = bypass + 4 ∧ exactWord probeBand.upper = bypass + 8 := by
  decide +kernel

private def capturedInput (limit : U64) : cutoff.CutoffInput :=
  ⟨0x4008000000000000#u64, 0x4022000000000000#u64, 0x4043800000000000#u64,
    probeBand.lower, probeBand.upper, 0x3ff0000000000000#u64, limit, 9#u32, 32#u32⟩

/-- The extracted kernel returns opposite verdicts on the sharp threshold
word and its immediate binary64 predecessor for these acquired endpoints. -/
theorem extracted_adjacent_limits :
    exactWord 0x4005e00000000000#u64 = 175/64 ∧
    exactWord 0x4005dfffffffffff#u64 = 175/64 - 1/2^51 ∧
    cutoff.check_cutoff (capturedInput 0x4005e00000000000#u64) = .ok (some true) ∧
    cutoff.check_cutoff (capturedInput 0x4005dfffffffffff#u64) = .ok (some false) :=
  ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

private def voltageOverflow (upper limit : U64) : cutoff.CutoffInput :=
  ⟨0x3ff0000000000001#u64, 0x3ff8000000000000#u64, 0x4000000000000000#u64,
    0#u64, upper, 0x3ff0000000000001#u64, limit, 0#u32, 1#u32⟩

private def gapOverflow (limit : U64) : cutoff.CutoffInput :=
  ⟨1#u64, 0x3ff0000000000000#u64, 0x4000000000000000#u64,
    0#u64, 0x3fe0000000000000#u64, 0x3ff0000000000000#u64, limit, 1#u32, 2#u32⟩

/-- The voltage product spans 157 significand bits in the first family.
In the second, adding a normal conductance to one minimum subnormal exceeds
the alignment range. A false companion bound settles either failed cutoff,
while a true companion leaves the arithmetic refusal visible. -/
theorem mixed_refusal_verdicts :
    cutoff.check_cutoff (voltageOverflow 0x3ff0000000000000#u64 0x3ff0000000000000#u64) =
      .ok (some false) ∧
    cutoff.check_cutoff (gapOverflow 0#u64) = .ok (some false) ∧
    cutoff.check_cutoff (voltageOverflow 0#u64 0x4000000000000000#u64) = .ok none ∧
    cutoff.check_cutoff (gapOverflow 0x3ff0000000000000#u64) = .ok none :=
  ⟨rfl, rfl, rfl, rfl⟩

private def wideSpan (upper limit : U64) : cutoff.CutoffInput :=
  ⟨0x3ff0000000000000#u64, 0x4000000000000000#u64, 0x4810000000000000#u64,
    0x4350000000000000#u64, upper, 0x3ff0000000000000#u64, limit, 0#u32, 1#u32⟩

private def widePowerGap : cutoff.CutoffInput :=
  ⟨0x3ff0000000000000#u64, 0x4000000000000000#u64, 0x4008000000000000#u64,
    1#u64, 0x3ff0000000000000#u64, 0x3ff0000000000000#u64, 0x3fe0000000000000#u64, 0#u32, 1#u32⟩

/-- The span between 2 and 2^130, or the gap from the minimum subnormal to 1,
cannot be aligned within the arithmetic budget. Both still permit an exact
failed voltage comparison. A zero outer power gap also bypasses the wide span. -/
theorem gap_specific_refusal :
    cutoff.check_cutoff (wideSpan 0x4350000000000001#u64 0x3fe0000000000000#u64) =
      .ok (some false) ∧
    cutoff.check_cutoff widePowerGap = .ok (some false) ∧
    cutoff.check_cutoff (wideSpan 0x4350000000000001#u64 0x3ff0000000000000#u64) = .ok none ∧
    cutoff.check_cutoff (wideSpan 0x4350000000000000#u64 0x3ff0000000000000#u64) =
      .ok (some true) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem contains_of_words {band : Bounds} {power : ℚ}
    (finite : FiniteWord band.lower ∧ FiniteWord band.upper)
    (range : exactWord band.lower ≤ power ∧ power ≤ exactWord band.upper) :
    Contains band (power : ℝ) := by
  have cast_word (word : U64) : (exactWord word : ℝ) = wordValue word := by
    simp only [exactWord, wordValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨finite.1, finite.2, ?_, ?_⟩
  · rw [← cast_word]
    exact_mod_cast range.1
  · rw [← cast_word]
    exact_mod_cast range.2

/-- At this cutoff the outer-gap arm is active. Its least admissible limit is
the binary64 number 175/64, so equality passes and every lower threshold fails. -/
theorem coincident_bands_threshold (limit : ℚ) :
    CutoffInequalities 3 9 39 (exactWord probeBand.lower) (exactWord probeBand.upper)
      1 limit 9 32 ↔ 175/64 ≤ limit := by
  rw [captured_words.2.2.1, captured_words.2.2.2]
  norm_num [CutoffInequalities, bypass]
  constructor
  · rintro ⟨_, gap, _⟩
    linarith only [gap]
  · intro h
    exact ⟨by linarith only [h], by linarith only [h], by linarith only [h]⟩

/-- The physical cap at 9/32 alone is below the network's true heat.
Taking a zero probe gap from the two identical bands would certify a false
bound. The correctly matched checker rejects that limit at every cutoff. -/
theorem physical_arm_alone_underbounds (p q : ℚ) :
    3 * (1 - 9/32 : ℚ) ^ 2 = 1587/1024 ∧ (1587/1024 : ℚ) < 27/16 ∧
    ¬ CutoffInequalities 3 9 39 (exactWord probeBand.lower) (exactWord probeBand.upper)
      1 (1587/1024) p q := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro checks
  have bound := matched.marked_heat_le_of_cutoff_words (V := 1) (by decide +kernel)
    (by intro v; fin_cases v <;> decide +kernel) (by decide +kernel) ⟨0, Or.inr rfl⟩
    baseline_steady divider_replay.2.1 divider_replay.2.2.1
    (b₀ := baseBand) (b₁ := probeBand) (b₂ := probeBand)
    (contains_of_words (by unfold FiniteWord; decide +kernel) (by decide +kernel))
    (contains_of_words (by unfold FiniteWord; decide +kernel) (by decide +kernel))
    (contains_of_words (by unfold FiniteWord; decide +kernel) (by decide +kernel)) checks
  rw [divider_replay.2.2.2.1] at bound
  exact (by decide +kernel : ¬ (27/16 : ℚ) ≤ 1587/1024) bound

end Max.BranchHeatProjection.CutoffAudit

/-- info: 'Max.BranchHeatProjection.CutoffAudit.physical_arm_alone_underbounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.CutoffAudit.physical_arm_alone_underbounds
