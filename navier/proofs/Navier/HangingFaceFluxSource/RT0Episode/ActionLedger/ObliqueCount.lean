import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Clamp
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Pieces
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Count
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Masses
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Sign
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Seven
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Five
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.OneCell
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Eleven

/-! Piece counts under oblique mass symmetry, using two-sided slope calibration and calibrated
graphs, at most `4n - 1` pieces for `n` cells with masses affine in `z = x₁ + x₂`, and the
calibrated examples with exactly five, seven and eleven pieces, certified in the landed
unit-interval sign language. The one-cell module is a partial calibration in the landed
one-sided class (slope formula, stop interval, ordinate bound, vertical equality condition)
with no piece-count theorem. -/
