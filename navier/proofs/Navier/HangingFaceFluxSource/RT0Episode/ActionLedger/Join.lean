import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Momentum
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Progress
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Sufficiency
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Marks
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Stops
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Count
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Length
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.AffineLift
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Order

/-! # The clamped momentum from minimality

Where the threshold, junction-count, comparison, slab-regularity and stability slices meet:
transfer of rate mass and the clamped momentum from minimality among graphs (`Graph`,
`Momentum`), a slab minimizer as a graph over progress (`Progress`), sufficiency under joint
convexity and its failure without (`Sufficiency`), one mark per arc and route agreement
(`Marks`), the Rolle step on inner stops (`Stops`), the two-cell count from minimality
(`Count`), action against length (`Length`), and the lattice of competitors with the order of
minimizing graphs (`Order`).
-/
