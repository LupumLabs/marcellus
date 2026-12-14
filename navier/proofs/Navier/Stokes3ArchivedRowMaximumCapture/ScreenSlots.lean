import Navier.Stokes3ArchivedRowMaximumCapture.InputIndex
import Navier.Stokes3MixedCoreCapture.Accumulation

/-! Exact admission of every slot in the original emitted maximum traversal. -/

open Aeneas Aeneas.Std Result
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row.mixed_core (input_at)
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (mixed_core_q40)

set_option autoImplicit false

/-- The integer mode decoded from the original X-major, Z-fastest box rank. -/
def slotMode (k : ℤ) : Mode := ![k / 589 - 6, k / 31 % 19 - 9, k % 31 - 15]

private theorem slot_mode_in_box {k : ℤ} (lo : 0 ≤ k) (hi : k < 7657) :
    InBox SharpNormal.fixtureBox (slotMode k) := by
  intro axis
  fin_cases axis
  · change |k / 589 - 6| ≤ 6
    exact abs_le.mpr ⟨by omega, by omega⟩
  · change |k / 31 % 19 - 9| ≤ 9
    exact abs_le.mpr ⟨by omega, by omega⟩
  · change |k % 31 - 15| ≤ 15
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- The exact decoder and price call give a successful miss at each excluded box rank,
and a successful nonnegative actual price at each retained rank. -/
theorem price_at_slot (k : I32) (lo : 0 ≤ k.val) (hi : k.val < 7657) :
    ∃ a : ModeWords, input_at k = ok a ∧ modeOfWords a = slotMode k.val ∧
      (slotMode k.val ∉ SharpNormal.candidateInputs → mixed_core_q40 a = ok (.Ok none)) ∧
      (slotMode k.val ∈ SharpNormal.candidateInputs →
        ∃ cost, mixed_core_q40 a = ok (.Ok (some cost)) ∧ 0 ≤ cost.val) := by
  obtain ⟨a, decoded, mode⟩ := input_at_returns k lo hi
  change modeOfWords a = slotMode k.val at mode
  refine ⟨a, decoded, mode, ?_, ?_⟩
  · intro omitted
    exact mixed_core_q40_none_of_not_candidate a (mode.symm ▸ slot_mode_in_box lo hi) (mode ▸ omitted)
  · intro retained
    obtain ⟨cost, call, nonneg, _, _⟩ := mixed_core_q40_physical a (mode ▸ retained) true 0 (fun _ => 0)
    exact ⟨cost, call, nonneg⟩

/-- Running the actual decoder and price source at a valid rank is a miss exactly
when the decoded mode is outside the complete analytic near catalogue. -/
theorem price_at_slot_none_iff (k : I32) (lo : 0 ≤ k.val) (hi : k.val < 7657) :
    ((do let a ← input_at k; mixed_core_q40 a) = ok (.Ok none)) ↔
      slotMode k.val ∉ SharpNormal.candidateInputs := by
  obtain ⟨a, decoded, _, missed, priced⟩ := price_at_slot k lo hi
  rw [decoded, bind_tc_ok]
  constructor
  · intro absent retained
    obtain ⟨cost, actual, _⟩ := priced retained
    rw [absent] at actual
    cases actual
  · exact missed

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.price_at_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.price_at_slot

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.price_at_slot_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.price_at_slot_none_iff
