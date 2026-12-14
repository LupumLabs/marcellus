import Navier.Analysis.PeakFrontierSign
import Navier.CyclicTail.PeakAcceleration
import Navier.CyclicTail.PeakPoint

/-!
# Signed third variation on the lattice

The center replay already computes the second action on the trial and
the Gram action on the correction. One additional generator application
on the correction turns these into a signed third-variation test.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Navier.Analysis MeasuredOrbit PeakFrontier PeakPropagation
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

theorem candidate_third_identity (u : Lattice) (t : ℝ) :
    ThirdIdentity candidateGram B candidateGainSq u t := by
  intro v _ _ _
  rw [candidateGram_third, B, neg_apply, inner_neg_left]
  ring

theorem decay_norm : ‖B‖ ≤ 1657 / 60 := by
  rw [B, norm_neg]
  exact weightedGenerator_norm

namespace PeakPropagation.Point

variable (p : Point) {u z : Lattice}

/-- This expression omits the slope term, which the transfer bounds
separately at every time. -/
def signedValue (u z : Lattice) : ℝ :=
  -2 * ⟪B u, p.second⟫_ℝ + 6 * (⟪z, p.second⟫_ℝ - 2 * ⟪B z, p.correction.value⟫_ℝ)

private theorem pairing {x a b : Lattice} {r s : ℝ} (hx : ‖x‖ ≤ r) (he : ‖a - b‖ ≤ s) :
    |⟪x, a⟫_ℝ - ⟪x, b⟫_ℝ| ≤ r * s := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hx he (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem round_variation {a b c x y z : ℝ}
    (test : -2 * x + 6 * (y - 2 * z) ∈ Set.Icc (-2.080) (-2.079))
    (ex : |a - x| ≤ 3.59 * (2 / 10 ^ 10))
    (ey : |b - y| ≤ 1.432 * (2 / 10 ^ 10))
    (ez : |c - z| ≤ 40 * (3 / 10 ^ 13)) :
    -2 * a + 6 * (b + -2 * c) ∈ Set.Icc (-2.081) (-2.078) := by
  constructor <;> linarith only [test.1, test.2, abs_le.mp ex, abs_le.mp ey, abs_le.mp ez]

theorem signedCenter (input : deletedFixed u) (correction : deletedFixed z) (h : p.Checks u z)
    (gen : ‖B u‖ ≤ 3.59) (par : |⟪u,z⟫_ℝ| ≤ 0.000001)
    (test : p.signedValue u z ∈ Set.Icc (-2.080) (-2.079)) :
    SignedCenter candidateGram B u z := by
  refine ⟨gen, par, ?_⟩
  have e := (p.derivative_errors h).2
  have cz : ‖B z‖ ≤ 40 := ((B.le_of_opNorm_le decay_norm z).trans
    (mul_le_mul_of_nonneg_left h.size (by norm_num))).trans (by norm_num)
  have zerr := pairing cz ((p.correction.bound z).trans h.correction)
  have val : candidateGram center z = flowGram center z :=
    (candidate_gram_of_deleted center correction.1 correction.2).1
  have vel : ⟪z, deriv candidateGram center z⟫_ℝ = -2 * ⟪B z, flowGram center z⟫_ℝ := by
    rw [candidateGram_slope, val, B, neg_apply, inner_neg_left]
    ring
  rw [(deleted_derivatives input).2, vel]
  exact round_variation test (pairing gen e) (pairing h.size e) zerr

end PeakPropagation.Point
end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_third_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_third_identity

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.decay_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.decay_norm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.signedCenter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.signedCenter
