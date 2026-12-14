import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Controls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Tail

/-! Compact Legendre inputs use the exact physical defect rows in local monomial
coordinates (`compactNativeMatrix`). Its real kernel identity supplies `ExactNativeRows` for this
assembly. Serialized multipliers require a verified row basis and order. The finite refutation
also requires an admitted stream with verified energy and pairing with the weighted transpose
field. `StrictCorrelation` checks the three resulting scalars. -/
