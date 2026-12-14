import Navier.Stokes3MidpointWordCapture.Arithmetic
import Navier.Stokes3PatchWeightCapture.Primary

/-! The exact five terms read from the original X-patch geometry. -/

namespace Navier.Stokes3MidpointWordCapture

open Aeneas Aeneas.Std Result
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row (word)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (PatchOrientation3)
open Navier.Stokes3PatchWeightCapture (frequencyAt midpointTurnX primaryWords)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

noncomputable section

abbrev Frequency := Array I64 3#usize

private abbrev widen := core.convert.num.FromI128I64.from
private abbrev addWord := core.num.U64.wrapping_add

/-- Each term passes the original stored integer frequency and the original
turn denominator, doubled only for a span half. -/
def primaryMidpointWords (frequency : Frequency) : Result U64 := do
  let plane ← word (widen (frequencyAt frequency 0)) 7#u64 20#u64
  let yStart ← word (widen (frequencyAt frequency 1)) 9#u64 10#u64
  let yHalfSpan ← word (widen (frequencyAt frequency 1)) 4#u64 30#u64
  let zStart ← word (widen (frequencyAt frequency 2)) 22#u64 25#u64
  let zHalfSpan ← word (widen (frequencyAt frequency 2)) 6#u64 50#u64
  ok (addWord (addWord (addWord (addWord plane yStart) yHalfSpan) zStart) zHalfSpan)

/-- Exact arithmetic of the five native floor operations on the original
physical X, Y and Z frequency words. -/
theorem primary_midpoint_words_displaced (orientation : PatchOrientation3) (frequency : Frequency)
    {out : U64} (actual : primaryMidpointWords frequency = ok out) :
    Displaced 5 out (midpointTurnX (primaryWords orientation) frequency) := by
  unfold primaryMidpointWords at actual
  obtain ⟨plane, calledPlane, afterPlane⟩ := bind_success (word (widen (frequencyAt frequency 0)) 7#u64 20#u64)
    _ _ actual
  obtain ⟨yStart, calledYStart, afterYStart⟩ := bind_success (word (widen (frequencyAt frequency 1)) 9#u64 10#u64)
    _ _ afterPlane
  obtain ⟨yHalfSpan, calledYSpan, afterYSpan⟩ := bind_success (word (widen (frequencyAt frequency 1)) 4#u64 30#u64)
    _ _ afterYStart
  obtain ⟨zStart, calledZStart, afterZStart⟩ := bind_success (word (widen (frequencyAt frequency 2)) 22#u64 25#u64)
    _ _ afterYSpan
  obtain ⟨zHalfSpan, calledZSpan, assembled⟩ := bind_success (word (widen (frequencyAt frequency 2)) 6#u64 50#u64)
    _ _ afterZStart
  have first := word_displaced _ _ _ (by decide : 0 < (20#u64).val) calledPlane
  have second := word_displaced _ _ _ (by decide : 0 < (10#u64).val) calledYStart
  have third := word_displaced _ _ _ (by decide : 0 < (30#u64).val) calledYSpan
  have fourth := word_displaced _ _ _ (by decide : 0 < (25#u64).val) calledZStart
  have fifth := word_displaced _ _ _ (by decide : 0 < (50#u64).val) calledZSpan
  have combination := displaced_add (displaced_add (displaced_add (displaced_add first second) third) fourth) fifth
  have output : addWord (addWord (addWord (addWord plane yStart) yHalfSpan) zStart) zHalfSpan = out :=
    Result.ok.inj assembled
  simp only [addWord] at output
  rw [output] at combination
  convert combination using 1
  change ((frequencyAt frequency 0).val : ℝ) * (7/20) +
    ((frequencyAt frequency 1).val : ℝ) * (9/10 + (4/15)/2) +
    ((frequencyAt frequency 2).val : ℝ) * (22/25 + (6/25)/2) = _
  simp only [widen, core.convert.num.FromI128I64.from_val_eq,
    show (7#u64).val = 7 by decide, show (20#u64).val = 20 by decide,
    show (9#u64).val = 9 by decide, show (10#u64).val = 10 by decide,
    show (4#u64).val = 4 by decide, show (30#u64).val = 30 by decide,
    show (22#u64).val = 22 by decide, show (25#u64).val = 25 by decide,
    show (6#u64).val = 6 by decide, show (50#u64).val = 50 by decide, Nat.cast_ofNat]
  ring

end
end Navier.Stokes3MidpointWordCapture

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_midpoint_words_displaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_midpoint_words_displaced
