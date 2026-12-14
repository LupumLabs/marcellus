import Navier.Stokes3ArchivedRowMaximumCapture.MaximumAccepted
import Navier.Stokes3ArchivedRowMaximumCapture.PriceCaps
import Navier.Stokes3MixedCoreCapture.Accumulation

/-! The checked finite arithmetic discharges the actual emitted near maximum. -/

open Aeneas Aeneas.Std Result
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row.mixed_core (Maximum fixture_maximum)
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (mixed_core_q40)

set_option autoImplicit false

/-- Every actual retained return word satisfies the original strict Q40 guard. -/
theorem mixed_core_q40_strict_cap (a : ModeWords) (cost : I128)
    (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (call : mixed_core_q40 a = ok (.Ok (some cost))) :
    100 * cost.val < 46 * 2 ^ 40 := by
  obtain ⟨rank, words, low, high, decoded, decoded_mode⟩ := near_has_index (modeOfWords a) near
  obtain ⟨again, read, raw_mode⟩ := input_at_returns rank low high
  rw [decoded, ok.injEq] at read
  subst again
  let k := rank.val.toNat
  have exactRank : (k : ℤ) = rank.val := Int.toNat_of_nonneg low
  have inRange : k < 7657 := by omega
  have rankMode : modeOfWords words = slotMode rank.val := raw_mode
  have same : modeOfWords a = slotMode (k : ℤ) :=
    decoded_mode.symm.trans (rankMode.trans (congrArg slotMode exactRank).symm)
  have retained : slotHit k = true := (slotHit_iff k).mpr (same ▸ near)
  obtain ⟨out, emitted, value⟩ := mixed_core_q40_fixture_word a near
  rw [call, ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at emitted
  subst out
  have priced : cost.val = mixedWordAtRank k := by
    rw [same] at value
    exact value
  rw [priced]
  exact price_cap_at_rank k inRange retained

/-- The actual emitted maximum accepts the original fixture, with exactly 584 priced hits. -/
theorem fixture_maximum_succeeds :
    ∃ out : Maximum, fixture_maximum = ok (.Ok out) ∧ out.count = 584#u16 :=
  fixture_maximum_succeeds_of_price_upper mixed_core_q40_strict_cap

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.mixed_core_q40_strict_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.mixed_core_q40_strict_cap

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_succeeds
