import Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion
import Navier.Stokes3FrameInitCapture.PhaseTrig
import Mathlib.Analysis.Real.Pi.Bounds

/-! The fixed Q48 character evaluation and the four physical scale powers. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchCharacter

open Aeneas Aeneas.Std Result
open Navier.Stokes3FrameInitCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

/-- The shifted numerator divided by the positive denominator of the exact rational turn
gives the captured word's real floor relation, including an exactly represented grid point. -/
theorem phase_word_floor (q : ℚ) (word : U64)
    (quotient : (word.val : ℤ) = q.num * 2 ^ 64 / (q.den : ℤ)) :
    (word.val : ℝ) ≤ (q : ℝ) * 2 ^ 64 ∧ (q : ℝ) * 2 ^ 64 < (word.val : ℝ) + 1 := by
  have positive : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have below := (Int.le_ediv_iff_mul_le positive).mp quotient.le
  have above : q.num * 2 ^ 64 < ((word.val : ℤ) + 1) * (q.den : ℤ) :=
    (Int.ediv_lt_iff_lt_mul positive).mp (by rw [← quotient]; omega)
  have realPositive : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ realPositive).mpr (by exact_mod_cast below),
    (div_lt_iff₀ realPositive).mpr (by exact_mod_cast above)⟩

theorem phase_floor_encloses (word : U64) (turn : ℝ) (out : PhaseTrig.Output)
    (floor : (word.val : ℝ) ≤ turn * 2 ^ 64 ∧ turn * 2 ^ 64 < (word.val : ℝ) + 1)
    (called : row.phase_of word = ok out) : PhaseTrig.Bounds out (2 * Real.pi * turn) := by
  have lower : (word.val : ℝ) / 2 ^ 64 ≤ turn := (div_le_iff₀ (by positivity)).2 floor.1
  refine PhaseTrig.phase_of_successful word out _ ?_ called
  refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero,
    PhaseEvaluationContact.wordAngle]
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left lower (by positivity))
  · have upper : turn < ((word.val : ℝ) + 1) / 2 ^ 64 :=
      (lt_div_iff₀ (by positivity)).2 floor.2
    have diff : turn - (word.val : ℝ) / 2 ^ 64 < 1 / 2 ^ 64 := by
      rw [add_div] at upper
      linarith
    calc
      _ = (2 * Real.pi) * (turn - (word.val : ℝ) / 2 ^ 64) := by ring
      _ < (2 * Real.pi) * (1 / 2 ^ 64) := mul_lt_mul_of_pos_left diff (by positivity)
      _ < _ := by nlinarith [Real.pi_pos]

noncomputable def tauLower : ℝ := 2 * (314159265358979323846 / 10 ^ 20)
noncomputable def tauUpper : ℝ := 2 * (314159265358979323847 / 10 ^ 20)

theorem tau_bounds : 0 < tauLower ∧ tauLower ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ tauUpper := by
  unfold tauLower tauUpper
  exact ⟨by norm_num, by linarith only [Real.pi_gt_d20], by linarith only [Real.pi_lt_d20]⟩

theorem inverse_tau_bounds :
    0 < tauUpper⁻¹ ∧ tauUpper⁻¹ ≤ (2 * Real.pi)⁻¹ ∧ (2 * Real.pi)⁻¹ ≤ tauLower⁻¹ := by
  obtain ⟨pos, lower, upper⟩ := tau_bounds
  exact ⟨inv_pos.mpr (pos.trans_le (lower.trans upper)), inv_anti₀ (by positivity) upper,
    inv_anti₀ pos lower⟩

theorem inverse_square_tau_bounds :
    0 < tauUpper⁻¹ ^ 2 ∧ tauUpper⁻¹ ^ 2 ≤ (2 * Real.pi)⁻¹ ^ 2 ∧
      (2 * Real.pi)⁻¹ ^ 2 ≤ tauLower⁻¹ ^ 2 := by
  obtain ⟨pos, lower, upper⟩ := inverse_tau_bounds
  exact ⟨pow_pos pos _, pow_le_pow_left₀ pos.le lower _, pow_le_pow_left₀ (by positivity) upper _⟩

/-- Scaling an outward character interval by a positive uncertain power of 2π. -/
theorem scaled_character {small large scale lo hi x : ℝ} (positive : 0 ≤ small)
    (scales : small ≤ scale ∧ scale ≤ large) (character : lo ≤ x ∧ x ≤ hi) :
    lo * (if lo < 0 then large else small) ≤ scale * x ∧
      scale * x ≤ hi * (if hi < 0 then small else large) := by
  have nonneg := positive.trans scales.1
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left character.1 nonneg)
    rw [mul_comm scale lo]
    split
    · exact mul_le_mul_of_nonpos_left scales.2 (by linarith)
    · exact mul_le_mul_of_nonneg_left scales.1 (by linarith)
  · refine (mul_le_mul_of_nonneg_left character.2 nonneg).trans ?_
    rw [mul_comm scale hi]
    split
    · exact mul_le_mul_of_nonpos_left scales.1 (by linarith)
    · exact mul_le_mul_of_nonneg_left scales.2 (by linarith)

open AbsolutePatchExpansion

/-- Pinned scale endpoints, in the native order inverse square, inverse, unit, linear. -/
noncomputable def powerBounds (exponent : ℤ) : ℝ × ℝ :=
  if exponent = -2 then (tauUpper⁻¹ ^ 2, tauLower⁻¹ ^ 2)
  else if exponent = -1 then (tauUpper⁻¹, tauLower⁻¹)
  else if exponent = 0 then (1, 1)
  else (tauLower, tauUpper)

theorem power_enclosed (exponent : ℤ) (range : -2 ≤ exponent ∧ exponent ≤ 1) :
    0 ≤ (powerBounds exponent).1 ∧
      (powerBounds exponent).1 ≤ (2 * Real.pi) ^ exponent ∧
      (2 * Real.pi) ^ exponent ≤ (powerBounds exponent).2 := by
  have cases : exponent = -2 ∨ exponent = -1 ∨ exponent = 0 ∨ exponent = 1 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · have h := inverse_square_tau_bounds
    have power : (2 * Real.pi) ^ (-2 : ℤ) = (2 * Real.pi)⁻¹ ^ 2 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, inv_pow]
    rw [power]
    exact And.intro h.1.le h.2
  · have h := inverse_tau_bounds
    simpa [powerBounds] using And.intro h.1.le h.2
  · norm_num [powerBounds]
  · simpa [powerBounds] using And.intro tau_bounds.1.le tau_bounds.2

/-- Lower or upper Q48 word of the selected captured trigonometric lane. -/
def laneWord (out : PhaseTrig.Output) (imaginary : Bool) (side : Fin 2) : ℤ :=
  (PhaseNormalization.endpoint (PhaseTurn.coordinateTwo out (if imaginary then 1 else 0)) side).val

private theorem scaled_lane (k : Key) (out : PhaseTrig.Output)
    (enclosed : PhaseTrig.Bounds out (2 * Real.pi * k.turns)) :
    let x := if k.imaginary then Real.sin (2 * Real.pi * k.turns) else Real.cos (2 * Real.pi * k.turns)
    (laneWord out k.imaginary 0 : ℝ) ≤ 2 ^ 48 * x ∧ 2 ^ 48 * x ≤ (laneWord out k.imaginary 1 : ℝ) := by
  dsimp only
  have bounds : PhaseNormalization.Contains (PhaseTurn.coordinateTwo out (if k.imaginary then 1 else 0))
      (if k.imaginary then Real.sin (2 * Real.pi * k.turns) else Real.cos (2 * Real.pi * k.turns)) := by
    cases h : k.imaginary
    · exact enclosed.1
    · exact enclosed.2.1
  simp only [PhaseNormalization.Contains, PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat] at bounds
  rw [mul_comm (2 ^ 48 : ℝ)]
  exact ⟨(div_le_iff₀ (by positivity)).mp bounds.1, (le_div_iff₀ (by positivity)).mp bounds.2⟩

/-- The raw integer floor binds the word to the combined phase of an actual expansion key.
The two outward rounding inequalities bind the returned Q48 endpoints to the selected
captured character words multiplied by the pinned endpoints used by the supplier. -/
theorem key_interval (R : AbsolutePatchExpansion.Reference) (G : Geometry) (k : Key)
    (member : k ∈ groupKeys R G) (word : U64) (out : PhaseTrig.Output) (lo hi : ℤ)
    (floor : (word.val : ℝ) ≤ k.turns * 2 ^ 64 ∧ k.turns * 2 ^ 64 < (word.val : ℝ) + 1)
    (called : row.phase_of word = ok out)
    (roundedLo : (lo : ℝ) ≤ (laneWord out k.imaginary 0 : ℝ) *
      (if laneWord out k.imaginary 0 < 0 then (powerBounds k.power).2 else (powerBounds k.power).1))
    (roundedHi : (laneWord out k.imaginary 1 : ℝ) *
      (if laneWord out k.imaginary 1 < 0 then (powerBounds k.power).1 else (powerBounds k.power).2) ≤ (hi : ℝ)) :
    (lo : ℝ) ≤ 2 ^ 48 * value k ∧ 2 ^ 48 * value k ≤ (hi : ℝ) := by
  have range : -2 ≤ k.power ∧ k.power ≤ 1 := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp member
    exact nodePower_bounds R G t.1
  have scale := power_enclosed k.power range
  have ch := scaled_lane k out (phase_floor_encloses word _ out floor called)
  have bound := scaled_character scale.1 scale.2 ch
  simp only [Int.cast_lt_zero] at bound
  have step := And.intro (roundedLo.trans bound.1) (bound.2.trans roundedHi)
  simpa only [value, mul_left_comm ((2 * Real.pi) ^ k.power) (2 ^ 48)] using step

end Navier.Stokes3Analytic.Observation.AbsolutePatchCharacter

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchCharacter.key_interval'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchCharacter.key_interval

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchCharacter.phase_word_floor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchCharacter.phase_word_floor
