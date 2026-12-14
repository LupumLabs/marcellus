import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Residual
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Degree
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.OneCell
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.TwoCell
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Oriented
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Gap
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Capacity
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Branch
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.TwoCellCount
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Cuts

/-! # From residual marks to a piece count

The algebra and line topology between the signed comparison theorem and the capacity
`4C + 3 + 4M`: the residual identity and its degrees (`Residual`, `Degree`, `Branch`), the one-
and two-cell stop residuals (`OneCell`, `TwoCell`), oriented roots of a cubic (`Oriented`), gap
accounting on the line (`Gap`), the capacity on natural numbers (`Capacity`), the conditional
two-cell count (`TwoCellCount`) and the cut-point count of one factor (`Cuts`). The comparison
theorem is not formalized here: the two-cell count takes the mark map and its properties as
named hypotheses. Of the plane-curve step, `Cuts` proves the count of polar and test points by
elimination; the count of retained branches is not formalized, so the mark budget `M` of the
capacity stays arithmetic whose geometric input `slab_pieces` takes as a hypothesis.

`two_cell_square_slack` records the slack of the general capacity at two cells: under the
hypotheses of `two_cell_eleven_of_momentum` the gap has at most `11` pieces, while
`capacity 2 0 4 = 543`.
-/

open Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

/-- **N10.** Two cells on the square: under the clamped momentum, orientation and one-mark
hypotheses of `two_cell_eleven_of_momentum` the slab has at most `11` pieces, strictly fewer than
the general capacity `capacity 2 0 4 = 543`. -/
theorem two_cell_square_slack {F : ℝ × ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hw : ContinuousOn (deriv y) (Ioo a b)) (hq : ClampedMomentum F a b y) {Q : Fin 2 → ℝ[X]}
    (hQ : ∀ k, Q k ≠ 0)
    (hdeg : ∀ k, (Q k).natDegree ≤ 3) (d₀ d₁ σ : Fin 2 → ℝ) (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ClampedMomentum F a b y → ∀ K ∈ innerStops a b (deriv y),
      Eligible (Q (mark K).1) (fun r => d₀ (mark K).1 + d₁ (mark K).1 * r) (σ (mark K).1)
        (mark K).2)
    (hinj : InjOn mark (innerStops a b (deriv y))) :
    (pieces a b (deriv y)).encard ≤ 11 ∧ (11 : ℕ∞) < capacity 2 0 4 ∧ capacity 2 0 4 = 543 := by
  refine ⟨two_cell_eleven_of_momentum hw hq hQ hdeg d₀ d₁ σ mark hmark hinj, ?_,
    capacity_two_square.1⟩
  rw [capacity_two_square.1]
  norm_num

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
