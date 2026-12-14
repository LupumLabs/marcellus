import Navier.Stokes3MidpointWordCapture.Source

/-! The three ordered original mode phases, with signed raw-index words. -/

namespace Navier.Stokes3RawPhaseWordCapture

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.Stokes3MidpointWordCapture (Displaced primary_phase_from_words)
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Lattice Navier.Stokes3Analytic.Reference
open NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row (word)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (RationalTurn3)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

abbrev Raw := Array I32 3#usize

def rawAt (raw : Raw) (index : Fin 3) : I32 := readAt raw ⟨index.val, index.isLt⟩

def rawMode (raw : Raw) : Mode := fun index => (rawAt raw index).val

/-- These are the phase fields of the same three primary seed modes in native order. -/
def primaryPhases : Array RationalTurn3 3#usize := Array.make 3#usize
  [⟨1#u32, 7#u32⟩, ⟨2#u32, 9#u32⟩, ⟨3#u32, 11#u32⟩]

noncomputable def primaryTurn (raw : Raw) : ℝ :=
  ∑ i, (rawMode raw i : ℝ) * (PrimarySeeds.turns i : ℝ)

private abbrev widen := core.convert.num.FromI128I32.from
private abbrev addWord := core.num.U64.wrapping_add

/-- The zero seed in the native fold adds no bits to its first Q64 word. -/
def primaryRawWords (raw : Raw) : Result U64 := do
  let a ← word (widen (rawAt raw 0)) 1#u64 7#u64
  let b ← word (widen (rawAt raw 1)) 2#u64 9#u64
  let c ← word (widen (rawAt raw 2)) 3#u64 11#u64
  ok (addWord (addWord a b) c)

theorem primary_raw_words_displaced (raw : Raw) {out : U64}
    (actual : primaryRawWords raw = ok out) : Displaced 3 out (primaryTurn raw) := by
  unfold primaryRawWords at actual
  obtain ⟨a, first, afterFirst⟩ := bind_success (word (widen (rawAt raw 0)) 1#u64 7#u64) _ _ actual
  obtain ⟨b, second, afterSecond⟩ := bind_success (word (widen (rawAt raw 1)) 2#u64 9#u64) _ _ afterFirst
  obtain ⟨c, third, afterThird⟩ := bind_success (word (widen (rawAt raw 2)) 3#u64 11#u64) _ _ afterSecond
  have precise := primary_phase_from_words _ _ _ a b c out first second third (Result.ok.inj afterThird).symm
  have turn : primaryTurn raw =
      ((rawAt raw 0).val : ℝ) * (1 / 7) + ((rawAt raw 1).val : ℝ) * (2 / 9) + ((rawAt raw 2).val : ℝ) * (3 / 11) := by
    rw [primaryTurn, Fin.sum_univ_three]
    norm_num [rawMode, PrimarySeeds.turns, Matrix.cons_val_two]
  exact turn ▸ precise

end Navier.Stokes3RawPhaseWordCapture

/-- info: 'Navier.Stokes3RawPhaseWordCapture.primary_raw_words_displaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RawPhaseWordCapture.primary_raw_words_displaced
