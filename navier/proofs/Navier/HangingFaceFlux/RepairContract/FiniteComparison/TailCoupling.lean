import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Cone
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Transfer
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Witness
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Schur
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ShiftedTail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FloorForms
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Controls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Refutation
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Correction
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ProductLift
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.StrongLimit
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FixedCoreLimit.Control
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EscapingModes
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EventualRefutation
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.WeakLift
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.WeakProjectionRecovery
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.InvisibleSpectrum
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ResidualCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.MixedScale
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CutoffCompression
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EvenSectorCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeRangeFloor
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.CyclicTransport
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.MovingWindows
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior.Physical
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.Certificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ChebyshevResponse
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.FloorTransfer
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.LocalFloor
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MomentTransport
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingQuotient
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingSchur
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Controls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.Asymptotic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ParityTail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalMovingQuotient
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ResidualGram
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ScalarResidual
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ShiftTransfer
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.WeightedGram
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TerminalShellCoercivity
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalSpectralMass
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalMoments
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalAmbiguity
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalParity
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalPolynomials
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalQuartic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailEnergy
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalEndpoint
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalTailCorrelation
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellRightInverse
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellTraceLift
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur

/-! Core and tail comparison over a weak gradient space `X` with projection `P`.
Orthogonal core and tail fields carry separate floors. The cone, finite-to-tail transfer,
detector enclosures, weighted Schur margin, exact Schur test, floor forms, witness refutation,
correction bound and product lift are implications.

The limit results cover one-sided recovery under strong projector convergence, the limiting
fixed-core comparison, and exact corner-grid arithmetic. The physical projector identification
and the binding of the full corner packet to model fields remain application premises.

The compact Legendre matrix has the exact real physical native kernel. Its range
constructor yields a field in the native quotient. A finite factor refutation also requires a
feasible stream with verified physical energy and signed pairing.

The half-plane lift proves orthogonality to the closed compact-gradient test space. To apply
the projected-recovery implication on the five-cell patch, identify that space through the
corner transform, verify the finite native inclusions, and supply the normalized model field,
feasible comparison stream, and their physical discrepancy and recovery bounds.

The endpoint construction gives degree-capped glued streams on the intact five-cell
patch. The corresponding infinite-order convergence is an analytic input. The finite
residual implication takes verified physical pairings and complete native and residual
spans. The spectral equivalence takes a verified channel intertwining and recovery for
each retained model, and vanishing core coupling. Using it for the physical large-order
floor requires identifying those channels and excluding the invisible approximate spectrum.

The even-sector certificate uses the full complementary solve error in each resolved direction.
The even-sector floor requires binding the conformal coordinates and verifying the complementary
coercivity and solve bounds. The cutoff bound exposes both degree bands and the continuum
commutator. Its exact trace repair keeps the coarse polynomial and both hanging restrictions.
The finite lower certificate uses all weighted native rows to cover the real physical quotient.
The selected-band test uses a conforming stream and gradient to certify an interior eigenvalue.
Its observation bounds apply to the whole exact band on the same five-cell quotient.
The terminal-shell transfer charges the full native projection or separate transverse control.
The directional result charges both action and probe errors in a quadratic moment sandwich.
Exact ambiguity controls show why one action or a small operator error alone can leave the band
mass unresolved. A physical mirror with verified action on the ambient spaces restricts this
probe and its selected-band projection to one reflection character.
The directional bounds derive the leakage pairing and energy upper bound from the native kernel.
The conforming physical power test supplies the native energy lower bound.
The tail lower estimate takes the conforming gradient, product and bulk bounds.
Polynomial and two-action squared-filter certificates charge errors on the same probe and
closed band. Endpoint collars use a checked real shift equation. Under the conforming product
and bulk estimates the closed-band rate is equivalent to the rate of the leakage projected
onto the moving exterior image of that band. The native-shell right inverse uses both whole
terminal rows and shortest lifts in the quotient by all old natives.

The constrained-shell transfer takes checked residual lower forms in the mass-minimal
quotient and charges their deficit to a weaker projection floor. The directional Gram
keeps cross pairings. The scalar residual bound uses the same physical projector for
both residuals. Shift comparison uses the same mixed load.

For the selected coarse unit trace, the full weak-native minimum tends to one and
approaches the registered minimum in physical mass norm. The construction uses an
admissible coarse comparison field in the actual weak kernel.

Capped glued streams exhaust the measured native kernel. The complete native and
registered terminal constraints agree at each supported degree, so the selected
physical fibers and minima agree degree by degree.

The Chebyshev response bounds the inverse-energy penalty in the same projection
metric. Two parity anchors with a summable degree debit give a retained floor.
Joint moment transport requires load and operator-action bounds in a common frame.

The two-action comparison keeps the first load's signed error in the second solve.
Its uniform implication requires both parity anchors and one-sided losses in physical mass. -/
