import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingCap
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingTest

/-! # No uniform finite ambient truncation for the regular four-site family

At the fixed radius r, every cutoff D fails on some regular member.
In the identity chart, even the third coordinate power alone has
bill at least one, for every exponent m and every finite collection
of output combinations and polynomial multipliers. Each output may
choose its own order up to D and valid first-2n normalization.

The statement concerns the specific ambient bill in HeightAdaptiveIdeal.
It allows arbitrarily large finite multiplier degrees. It leaves open
a cutoff chosen after ε, smaller radii and remeasurement on the
transverse zero set. The physical reduced disk of this same member
already succeeds at price two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingFailure

open Electrostatics MvPolynomial Finset BranchJetRing BranchJetRingChart
open HeightAdaptiveRingCap HeightAdaptiveIdeal HeightAdaptiveMap
open BranchJetRingDisk BranchJetRingTest

set_option autoImplicit false
noncomputable section

variable {D : ℕ} {ε : ℝ}

def Reject (ε : ℝ) (D : ℕ) :=
  ∀ m l, ∀ a : Fin l → Term p (q ε) 0 r, (∀ i, (a i).degree ≤ D) →
    1 ≤ bill standard a (X 2 ^ m)

theorem refusal (small : |ε| ≤ threshold D) : Reject ε D := by
  intro m l a cap
  let P := (X 2 ^ m : BranchFormShear.Form)
  let Q := ∑ i, (a i).poly standard
  have evalP : eval e P = 1 := by
    rw [show P = _ from rfl,map_pow,eval_X]
    simp [e,BranchFlatModel.basis]
  have cost : |eval e Q| ≤ ∑ i, (a i).fee := by
    unfold Q
    rw [map_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => term small (a i) (cap i))
  have add := (abs_add_le _ _).trans (add_le_add
    (HeightAdaptiveInterior.value unit_e (P-Q)) cost)
  rwa [map_sub,sub_add_cancel,evalP,abs_one] at add

theorem example_for (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ Nondegenerate p (q ε) 0 ∧ Ambient ε ∧
      Nonempty (BranchJetAxis.Chart ε) ∧
      BranchJetDisk.Signal (continuation ε) BranchJetAxis.width (ceiling ε) 1 2 ∧
      Reject ε D := by
  have lo := HeightAdaptiveRingCap.positive D
  have hi := upper D
  exact ⟨threshold D,lo,hi,regular lo hi,cert lo.le hi,BranchJetAxis.chart lo.le hi,
    price lo.ne',refusal (abs_of_pos lo).le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingFailure
