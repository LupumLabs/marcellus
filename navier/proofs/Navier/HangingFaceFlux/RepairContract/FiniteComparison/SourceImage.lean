import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Tail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Image
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Affine
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.LiftCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Controls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.OrderZero

/-! Source-image comparison over a represented space `V` and a weak gradient space `W`.
The image identity, relative tail, affine span reduction and lift certificate are abstract
implications. The order-zero `xy` and anchor controls are physical on the RT₀ patch. The
canonical image at order `k`, its rank and the order-`k` matrices are not established here. -/
