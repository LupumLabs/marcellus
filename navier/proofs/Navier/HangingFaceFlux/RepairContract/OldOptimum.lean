import Navier.HangingFaceFlux.RepairContract.OldOptimum.Baseline
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingBound
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingFaces
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

/-! Exact old-optimum control on the equal-size RT₀ grid and constructive one-ring
coarsening with physical correction bounded by ten times the parent gradient error. -/
