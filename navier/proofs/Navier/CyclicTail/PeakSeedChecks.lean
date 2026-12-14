import Navier.CyclicTail.PeakSeedGauge
import Navier.CyclicTail.PeakSeedGenerator
import Navier.CyclicTail.PeakDualDefect

/-!
# Remaining finite checks on the concrete center proposal

The frame, normalization, support, correction size, parallel component
and generator estimate have already been checked. A single polynomial
replay supplies the remaining measurements and signed variation.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed

open Octant PeakPropagation Navier.Analysis MeasuredOrbit PeakFrontier

set_option autoImplicit false
noncomputable section

variable (p : Replay (frame 15) 13)

/-- Four propagation errors, eight static checks and the signed test.
The separate spectral count is not a polynomial measurement. -/
def Remaining : Prop :=
  let a := (frame 15).dot u p.base.dual.value
  let slope := (frame 15).dot u p.first
  let rhs := p.first - slope • u
  let shift := a • z - p.correction.dual.value
  p.base.error u ≤ 9 / 10 ^ 14 ∧
  p.once.error (Frame.forward (frame 15).table u) ≤ 1 / 10 ^ 12 ∧
  p.twice.error (Frame.forward (frame 15).table (Frame.forward (frame 15).table u)) ≤ 1 / 10 ^ 11 ∧
  p.correction.error z ≤ 3 / 10 ^ 13 ∧
  a ∈ Set.Icc 1.03220291454789 1.03220291454791 ∧
  (frame 15).length (p.base.dual.value - a • u) ≤ 1 / 10 ^ 8 ∧
  |slope| ≤ 0.000005 ∧
  (frame 15).length p.first ≤ 0.35299 ∧
  (frame 15).length p.second ≤ 2.1749 ∧
  (frame 15).dot u p.second ∈ Set.Icc (-1.87499) (-1.87491) ∧
  2 * (frame 15).dot rhs z - (frame 15).dot z shift ≤ 0.359 ∧
  (frame 15).length (rhs - shift) ≤ 1 / 10 ^ 8 ∧
  Gauge.signedValue p u z ∈ Set.Icc (-2.080) (-2.079)

/-- Guard both directions against drift in the generic replay contract. -/
theorem remaining_iff : Remaining p ↔
    p.Checks u z ∧ Gauge.signedValue p u z ∈ Set.Icc (-2.080) (-2.079) := by
  simp only [Remaining, Replay.Checks, correction_norm, true_and, and_assoc]

theorem center_data (tests : Remaining p) (count : CenterCount) :
    Measurements candidateGram ((frame 15).synth u) ((frame 15).synth z) ∧
    SignedCenter candidateGram B ((frame 15).synth u) ((frame 15).synth z) := by
  obtain ⟨checks, signed⟩ := (remaining_iff p).mp tests
  have pad := padded (by decide : 11 ≤ 13)
  constructor
  · rw [u, Frame.synth_smul]
    exact p.measurements (covers 15) raw z (fun i hi => (pad i hi).1) raw_ne checks count
  · refine p.signedCenter (covers 15) u z (fun i hi => ?_) (fun i hi => (pad i hi).2)
      checks generator ?_ signed
    · simp [u, (pad i hi).1]
    · rw [abs_le]
      constructor <;> linarith only [parallel_window.1, parallel_window.2]

private theorem mass_u : (frame 15).mass u = 1 := by
  rw [← Frame.norm_synth_sq, lattice.1, one_pow]

/-- The corrected scalar output alone gives a lower certificate. -/
theorem center_lower (a : Pair (frame 15) 13)
    (low : 1.0322029145479059 ≤ DualDefect.Finite.lower a u) :
    1.0322029145479059 ≤ candidateGainSq center := by
  have nonzero := ((frame 15).mass_pos_iff u).mp (by rw [mass_u]; norm_num)
  exact DualDefect.Finite.candidate_lower a u ((covers 15).mono (by decide)) nonzero
    (by rwa [mass_u, mul_one])

/-- Only the strict sector upper certificate needs the separate count. -/
theorem center_upper (a : Pair (frame 15) 13) (count : CenterCount)
    (high : (1.0322029145479061 - 0.966) *
      (DualDefect.Finite.upper a u - 1.0322029145479061) +
      (a.error u + (frame 15).length (a.dual.value - (1.0322029145479061 : ℝ) • u)) ^ 2 < 0) :
    candidateGainSq center < 1.0322029145479061 :=
  DualDefect.Finite.candidate_upper a u ((covers 15).mono (by decide)) count (by norm_num)
    (by rwa [mass_u, mul_one])

end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.remaining_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.remaining_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_data' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_data

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_lower

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_upper
