import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Interval
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Legendre
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.TwoInterval
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.TopMode
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Dimensions
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.RedRefined
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Coverage
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.GreenCell
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Green
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.GreenSix
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.BubbleWeight
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.SixTests
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.IncrementTwo
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Bubble
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.CellGreen
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Eval
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Faces
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Flux
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.RealKernel
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Meaning
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Gradient
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.GradientConverse

/-! Order-k assembly on the five-cell hanging patch: cell-local rational calculus with its
interval-integral meaning, Legendre orthogonality and norms, and the two-interval moment rank, for
all degrees; the increment-one obstruction for every `k` in the coefficient model; the patch Green
identity against tied five-cell tests and continuous six-rectangle tests for every order;
detection of the native kernel by six-rectangle tests of degree `k + 2` at every order; at every
order, the native kernel over ℚ and ℝ as the coefficient vectors whose physical L² evaluation
annihilates the gradients of globally `C¹` scalars; at every order, the five-cell and six-rectangle
work as the physical L² pairing of broken gradients with that evaluation; at every degree, the broken
gradients of continuous six-rectangle scalars in the orthogonal complement of the weak kernel;
at every order, the gradient kernel as the fields of `rtSpace` whose evaluation lies in it;
kernel-checked dimension and coverage instances at fixed `k`. Ledger: `PhysicalRTk/README.adoc`. -/
