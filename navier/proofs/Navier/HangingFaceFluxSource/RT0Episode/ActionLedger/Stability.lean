import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Exponents
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Interpolation
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Truncation
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Progress
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Gronwall
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Coercivity
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.MetricBounds
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.ClosedLens
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Ordering
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Paste
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Exchange
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.HeightConvex
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.InterpolationL1
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.ShortGrowth
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.GrowthControls

/-! How minimizers move with their endpoints: the exact two-cell family and its exponents,
interpolation, truncation, progress inverse and short chords, uniform quadratic growth, and
ordered routes. Then the first steps of a position estimate without a costate: cut and paste for
graph functionals (`Paste`), exchange of slopes between ordered graphs (`Exchange`), convexity
of a perspective density in the height alone (`HeightConvex`), and interpolation from `L¹`
(`InterpolationL1`). -/
