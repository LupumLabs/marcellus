import Navier.Semantics.BinaryEncoding
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact comparison of the archived primary normal words with the degree-two enclosure. -/

namespace Navier.Stokes3Analytic.Observation.DegreeTwoArchivedWords

open Set Navier.Semantics.BinaryEncoding

/-- Positive binary64 magnitude in real units, with nonfinite words refused. -/
noncomputable def positiveValue (word : ℕ) : Option ℝ :=
  Option.map (fun (n : ℕ) => (n : ℝ) / (2 : ℝ) ^ (1074 : ℕ)) (decode .binary64 word)

private theorem of_decoded_units {word mantissa scale shift : ℕ}
    (decoded : decode .binary64 word = some (mantissa * 2 ^ scale)) (parts : 1074 = scale + shift) :
    positiveValue word = some ((mantissa : ℝ) / (2 : ℝ) ^ shift) := by
  unfold positiveValue
  rw [decoded]
  apply congrArg some
  push_cast
  rw [parts, pow_add, mul_comm ((2 : ℝ) ^ scale) ((2 : ℝ) ^ shift)]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))

/-- The signed traction comparison uses the actual rounded paired word. -/
theorem paired_decoded :
    positiveValue 0x3f94adccb2bf0136 = some (5820594218008886 / 288230376151711744) := by
  have decoded := of_decoded_units (word := 0x3f94adccb2bf0136) (mantissa := 5820594218008886)
    (scale := 1016) (shift := 58) (by decide +kernel) (by decide)
  exact decoded.trans (congrArg (fun d : ℝ => some (5820594218008886 / d)) (by norm_num))

/-- The control retains the computed velocity and substitutes the original prescribed pressure. -/
theorem baseline_pressure_decoded :
    positiveValue 0x3fad6e17f530a885 = some (8283823501518981 / 144115188075855872) := by
  have decoded := of_decoded_units (word := 0x3fad6e17f530a885) (mantissa := 8283823501518981)
    (scale := 1017) (shift := 57) (by decide +kernel) (by decide)
  exact decoded.trans (congrArg (fun d : ℝ => some (8283823501518981 / d)) (by norm_num))

/-- One independent widened interval suffices to pass the pair and reject the pressure control. -/
theorem primary_decisions {truth : ℝ}
    (enclosure : truth ∈ Icc (20013 / 10 ^ 6 - 808 / 10 ^ 6) (20014 / 10 ^ 6 + 808 / 10 ^ 6)) :
    ∃ paired control : ℝ,
      positiveValue 0x3f94adccb2bf0136 = some paired ∧
      positiveValue 0x3fad6e17f530a885 = some control ∧
      |paired - truth| ≤ 1 / 500 ∧ 1 / 500 < control - truth := by
  refine ⟨_, _, paired_decoded, baseline_pressure_decoded, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [enclosure.2]
  · linarith [enclosure.1]
  · linarith [enclosure.2]

end Navier.Stokes3Analytic.Observation.DegreeTwoArchivedWords

/-- info: 'Navier.Stokes3Analytic.Observation.DegreeTwoArchivedWords.primary_decisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.DegreeTwoArchivedWords.primary_decisions
