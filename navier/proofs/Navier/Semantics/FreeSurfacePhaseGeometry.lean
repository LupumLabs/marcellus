import Navier.FreeSurface.PhaseModel
import Navier.Semantics.FreeSurfacePhaseTaylor
import Navier.Semantics.FreeSurfacePhaseRounding

/-! Radian geometry and enclosure of the actual integer phase centers. -/

namespace Navier.Semantics.FreeSurfacePhaseGeometry

open Navier.FreeSurface

noncomputable section

local notation "T" => (PhaseModel.scale : ℝ)

def phaseAngle (phase : ℕ) : ℝ :=
  Real.pi * (phase : ℝ) / (PhaseModel.half : ℝ)

def dotAngle (firstMode secondMode : ℤ) (firstCoordinate secondCoordinate : ℕ) : ℝ :=
  2 * Real.pi * ((firstMode : ℝ) * firstCoordinate + (secondMode : ℝ) * secondCoordinate) /
    (PhaseModel.period : ℝ)

theorem normalization_floor_error (value : ℤ) :
    |(PhaseModel.normalize value : ℝ) / T -
        ((PhaseModel.rootWord : ℝ) / T) * ((value : ℝ) / T)| < 1 / T := by
  let numerator := PhaseModel.rootWord * value.natAbs
  have lower := Nat.div_mul_le_self numerator PhaseModel.scale
  have identity := Nat.div_add_mod numerator PhaseModel.scale
  have remainder := Nat.mod_lt numerator PhaseModel.scale_pos
  have upper : numerator < (numerator / PhaseModel.scale + 1) * PhaseModel.scale := by nlinarith
  have lower_real : ((numerator / PhaseModel.scale : ℕ) : ℝ) * T ≤ numerator := by
    exact_mod_cast lower
  have upper_real : (numerator : ℝ) <
      (((numerator / PhaseModel.scale : ℕ) : ℝ) + 1) * T := by exact_mod_cast upper
  by_cases negative : value < 0
  · have represented : (value : ℝ) = -(value.natAbs : ℝ) := by
      exact_mod_cast Int.eq_neg_natAbs_of_nonpos negative.le
    simp only [PhaseModel.normalize, if_pos negative, Int.cast_neg, Int.cast_natCast]
    rw [represented, abs_lt]
    norm_num [numerator, PhaseModel.scale, PhaseModel.rootWord] at lower_real upper_real ⊢
    constructor <;> nlinarith
  · have represented : (value : ℝ) = (value.natAbs : ℝ) := by
      have represented := congrArg (fun integer : ℤ => (integer : ℝ))
        (Int.eq_natAbs_of_nonneg (le_of_not_gt negative))
      simpa only [Int.cast_natCast] using represented
    simp only [PhaseModel.normalize, if_neg negative, Int.cast_natCast]
    rw [represented, abs_lt]
    norm_num [numerator, PhaseModel.scale, PhaseModel.rootWord] at lower_real upper_real ⊢
    constructor <;> nlinarith

private theorem normalized_series_error {value : ℤ} {f : ℝ}
    (approximation : |(value : ℝ) / T - f| < (105 / 4 : ℝ) / T)
    (bounded : |f| ≤ 1) :
    |(PhaseModel.normalize value : ℝ) / T - Real.sqrt 2 * f| < 64 / T := by
  have bound := FreeSurfacePhaseTaylor.normalization_budget
    (w := (value : ℝ) / T) (f := f) (center := (PhaseModel.normalize value : ℝ) / T)
    (by simpa [PhaseModel.scale, FreeSurfacePhaseTaylor.scale] using approximation)
    (by simpa [PhaseModel.scale, PhaseModel.rootWord, FreeSurfacePhaseTaylor.scale]
      using normalization_floor_error value) bounded
  simpa [PhaseModel.scale, FreeSurfacePhaseTaylor.scale] using bound

theorem phaseAngle_decomposition (phase : ℕ) :
    phaseAngle phase = phaseAngle (phase % PhaseModel.quarter) +
      ((phase / PhaseModel.quarter : ℕ) : ℝ) * (Real.pi / 2) := by
  have identity : (phase : ℝ) = ((phase % PhaseModel.quarter : ℕ) : ℝ) +
      (PhaseModel.quarter : ℝ) * ((phase / PhaseModel.quarter : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div phase PhaseModel.quarter).symm
  unfold phaseAngle
  rw [identity]
  norm_num [PhaseModel.quarter, PhaseModel.half]
  ring

theorem folded_trig (phase : ℕ) :
    Real.cos (phaseAngle (phase % PhaseModel.quarter)) =
      (if PhaseModel.eighth < phase % PhaseModel.quarter then
        Real.sin (FreeSurfacePhaseRounding.reducedAngle phase)
      else Real.cos (FreeSurfacePhaseRounding.reducedAngle phase)) ∧
    Real.sin (phaseAngle (phase % PhaseModel.quarter)) =
      (if PhaseModel.eighth < phase % PhaseModel.quarter then
        Real.cos (FreeSurfacePhaseRounding.reducedAngle phase)
      else Real.sin (FreeSurfacePhaseRounding.reducedAngle phase)) := by
  by_cases reflected : PhaseModel.eighth < phase % PhaseModel.quarter
  · have within := Nat.mod_lt phase (by norm_num [PhaseModel.quarter] : 0 < PhaseModel.quarter)
    have folded : PhaseModel.folded phase = PhaseModel.quarter - phase % PhaseModel.quarter := by
      simp only [PhaseModel.folded, if_pos reflected]
    have angle : phaseAngle (phase % PhaseModel.quarter) =
        Real.pi / 2 - FreeSurfacePhaseRounding.reducedAngle phase := by
      rw [phaseAngle, FreeSurfacePhaseRounding.reducedAngle, folded, Nat.cast_sub within.le]
      norm_num [PhaseModel.quarter, PhaseModel.half]
      ring
    simp only [if_pos reflected, angle, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, and_self]
  · have folded : PhaseModel.folded phase = phase % PhaseModel.quarter := by
      simp only [PhaseModel.folded, if_neg reflected]
    have angle : phaseAngle (phase % PhaseModel.quarter) =
        FreeSurfacePhaseRounding.reducedAngle phase := by
      rw [phaseAngle, FreeSurfacePhaseRounding.reducedAngle, folded]
    simp only [if_neg reflected, angle, and_self]

private theorem quadrant_cases (phase : ℕ) (bounded : phase < PhaseModel.period) :
    phase / PhaseModel.quarter = 0 ∨ phase / PhaseModel.quarter = 1 ∨
      phase / PhaseModel.quarter = 2 ∨ phase / PhaseModel.quarter = 3 := by
  norm_num [PhaseModel.period, PhaseModel.quarter] at bounded ⊢
  omega

private theorem quadrant_trig (phase : ℕ) (bounded : phase < PhaseModel.period) :
    let angle := phaseAngle (phase % PhaseModel.quarter)
    Real.cos (phaseAngle phase) =
      (if phase / PhaseModel.quarter = 0 then Real.cos angle
      else if phase / PhaseModel.quarter = 1 then -Real.sin angle
      else if phase / PhaseModel.quarter = 2 then -Real.cos angle
      else Real.sin angle) ∧
    Real.sin (phaseAngle phase) =
      (if phase / PhaseModel.quarter = 0 then Real.sin angle
      else if phase / PhaseModel.quarter = 1 then Real.cos angle
      else if phase / PhaseModel.quarter = 2 then -Real.sin angle
      else -Real.cos angle) := by
  dsimp only
  rcases quadrant_cases phase bounded with zero | first | second | third
  · have angle : phaseAngle phase = phaseAngle (phase % PhaseModel.quarter) := by
      have decomposition := phaseAngle_decomposition phase
      simpa only [zero, Nat.cast_zero, zero_mul, add_zero] using decomposition
    simp only [zero, if_true, angle, and_self]
  · have angle : phaseAngle phase = phaseAngle (phase % PhaseModel.quarter) + Real.pi / 2 := by
      have decomposition := phaseAngle_decomposition phase
      simpa only [first, Nat.cast_one, one_mul] using decomposition
    simp [first, angle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · have angle : phaseAngle phase = phaseAngle (phase % PhaseModel.quarter) + Real.pi := by
      have decomposition := phaseAngle_decomposition phase
      rw [second] at decomposition
      norm_num at decomposition
      linarith
    simp [second, angle, Real.cos_add_pi, Real.sin_add_pi]
  · have angle : phaseAngle phase =
        (phaseAngle (phase % PhaseModel.quarter) + Real.pi) + Real.pi / 2 := by
      have decomposition := phaseAngle_decomposition phase
      rw [third] at decomposition
      norm_num at decomposition
      linarith
    simp [third, angle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_add_pi, Real.sin_add_pi]

private theorem negate_error {x y bound : ℝ} (error : |x - y| < bound) :
    |-x + y| < bound := by
  have identity : -x + y = -(x - y) := by ring
  rw [identity, abs_neg]
  exact error

theorem centers_error (phase : ℕ) (bounded : phase < PhaseModel.period) :
    |((PhaseModel.centers phase).1 : ℝ) / T - Real.sqrt 2 * Real.cos (phaseAngle phase)| < 64 / T ∧
      |((PhaseModel.centers phase).2 : ℝ) / T - Real.sqrt 2 * Real.sin (phaseAngle phase)| < 64 / T := by
  let cosine : ℤ := PhaseModel.normalize (PhaseModel.series PhaseModel.scale (PhaseModel.square phase) 1)
  let sine : ℤ := PhaseModel.normalize
    (PhaseModel.series (PhaseModel.angle phase) (PhaseModel.square phase) 2)
  let first : ℤ := if PhaseModel.eighth < phase % PhaseModel.quarter then sine else cosine
  let second : ℤ := if PhaseModel.eighth < phase % PhaseModel.quarter then cosine else sine
  have cosine_error := normalized_series_error (FreeSurfacePhaseRounding.cosine_series_error phase)
    (Real.abs_cos_le_one (FreeSurfacePhaseRounding.reducedAngle phase))
  have sine_error := normalized_series_error (FreeSurfacePhaseRounding.sine_series_error phase)
    (Real.abs_sin_le_one (FreeSurfacePhaseRounding.reducedAngle phase))
  have selected :
      |(first : ℝ) / T - Real.sqrt 2 * Real.cos (phaseAngle (phase % PhaseModel.quarter))| < 64 / T ∧
      |(second : ℝ) / T - Real.sqrt 2 * Real.sin (phaseAngle (phase % PhaseModel.quarter))| < 64 / T := by
    rw [(folded_trig phase).1, (folded_trig phase).2]
    by_cases reflected : PhaseModel.eighth < phase % PhaseModel.quarter
    · simpa only [first, second, cosine, sine, if_pos reflected] using ⟨sine_error, cosine_error⟩
    · simpa only [first, second, cosine, sine, if_neg reflected] using ⟨cosine_error, sine_error⟩
  have model : PhaseModel.centers phase =
      if phase / PhaseModel.quarter = 0 then (first, second)
      else if phase / PhaseModel.quarter = 1 then (-second, first)
      else if phase / PhaseModel.quarter = 2 then (-first, -second)
      else (second, -first) := rfl
  rw [model, (quadrant_trig phase bounded).1, (quadrant_trig phase bounded).2]
  rcases quadrant_cases phase bounded with zero | one | two | three
  · simpa only [zero, if_true, Prod.fst, Prod.snd] using selected
  · constructor
    · simpa [one, neg_div, mul_neg] using negate_error selected.2
    · simpa [one] using selected.1
  · constructor
    · simpa [two, neg_div, mul_neg] using negate_error selected.1
    · simpa [two, neg_div, mul_neg] using negate_error selected.2
  · constructor
    · simpa [three] using selected.2
    · simpa [three, neg_div, mul_neg] using negate_error selected.1

theorem reducedPhase_trig (firstMode secondMode : ℤ) (firstCoordinate secondCoordinate : ℕ) :
    Real.cos (phaseAngle (PhaseModel.reducedPhase firstMode secondMode firstCoordinate secondCoordinate)) =
      Real.cos (dotAngle firstMode secondMode firstCoordinate secondCoordinate) ∧
    Real.sin (phaseAngle (PhaseModel.reducedPhase firstMode secondMode firstCoordinate secondCoordinate)) =
      Real.sin (dotAngle firstMode secondMode firstCoordinate secondCoordinate) := by
  let dot : ℤ := firstMode * firstCoordinate + secondMode * secondCoordinate
  have remainder_nonnegative : 0 ≤ dot % (PhaseModel.period : ℤ) :=
    Int.emod_nonneg dot (by norm_num [PhaseModel.period])
  have represented :
      (PhaseModel.reducedPhase firstMode secondMode firstCoordinate secondCoordinate : ℤ) =
        dot % (PhaseModel.period : ℤ) := by
    exact Int.toNat_of_nonneg remainder_nonnegative
  have identity : dot =
      (PhaseModel.reducedPhase firstMode secondMode firstCoordinate secondCoordinate : ℤ) +
        (PhaseModel.period : ℤ) * (dot / (PhaseModel.period : ℤ)) := by
    rw [represented]
    exact (Int.emod_add_mul_ediv dot (PhaseModel.period : ℤ)).symm
  have real_identity : (firstMode : ℝ) * firstCoordinate + (secondMode : ℝ) * secondCoordinate =
      (PhaseModel.reducedPhase firstMode secondMode firstCoordinate secondCoordinate : ℝ) +
        (PhaseModel.period : ℝ) * ((dot / (PhaseModel.period : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast identity
  have angle : dotAngle firstMode secondMode firstCoordinate secondCoordinate =
      phaseAngle (PhaseModel.reducedPhase firstMode secondMode firstCoordinate secondCoordinate) +
        ((dot / (PhaseModel.period : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold dotAngle phaseAngle
    rw [real_identity]
    norm_num [PhaseModel.period, PhaseModel.half]
    ring
  constructor
  · rw [angle, Real.cos_add_int_mul_two_pi]
  · rw [angle, Real.sin_add_int_mul_two_pi]

end

end Navier.Semantics.FreeSurfacePhaseGeometry
