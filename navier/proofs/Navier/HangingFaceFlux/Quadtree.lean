import Navier.HangingFaceFlux.Quadtree.Mesh
import Navier.HangingFaceFlux.Quadtree.Flux
import Navier.HangingFaceFlux.Quadtree.Conservation
import Navier.HangingFaceFlux.Quadtree.Charts
import Navier.HangingFaceFlux.Quadtree.IntervalCover
import Navier.HangingFaceFlux.Quadtree.Remesh
import Navier.HangingFaceFlux.Quadtree.Counterexamples
import Navier.HangingFaceFlux.Quadtree.LocalGlobal
import Navier.HangingFaceFlux.Quadtree.RingComposition
import Navier.HangingFaceFlux.Quadtree.RingCounterexamples
import Navier.HangingFaceFlux.Quadtree.ParentLoss
import Navier.HangingFaceFlux.Quadtree.ParentLossCounterexamples
import Navier.HangingFaceFlux.Quadtree.SquareCheckerboard
import Navier.HangingFaceFlux.Quadtree.WeakCharts
import Navier.HangingFaceFlux.Quadtree.DualGapPairing
import Navier.HangingFaceFlux.Quadtree.DualGap
import Navier.HangingFaceFlux.Quadtree.DualGapControls
import Navier.HangingFaceFlux.Quadtree.DualScale
import Navier.HangingFaceFlux.Quadtree.DualScaleControls

/-! Composition laws for exact rational five-cell RT₀ chart models on a 2:1 balanced quadtree.
They do not speak about fixed-point certificates without an exact encoding. Balance under
remeshing, chart existence and multiplicity, conservation, geometric side coverage, frozen chart
repairs, amounts under remeshing, simultaneous one-ring coarsening, the parent-loss form and
weak coarsening, exact counterexamples to the tempting shortcuts, the model shadows of the
local-to-global lemmas, the exact dual gap, and integral zero-gap duals at word optima. -/
