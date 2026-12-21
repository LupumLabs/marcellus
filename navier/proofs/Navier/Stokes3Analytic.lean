import Navier.Stokes3Analytic.Continuation
import Navier.Stokes3Analytic.SchurSparseDef
import Navier.Stokes3Analytic.SchurReplay
import Navier.Stokes3Analytic.SchurSparse
import Navier.Stokes3Analytic.DatumRecord
import Navier.Stokes3Analytic.DatumEnergy
import Navier.Stokes3Analytic.CentreRecord
import Navier.Stokes3Analytic.CentreEnergy
import Navier.Stokes3Analytic.Trap
import Navier.Stokes3Analytic.EnergyIdentity
import Navier.Stokes3Analytic.TailBarrier
import Navier.Stokes3Analytic.CentreTrap
import Navier.Stokes3Analytic.TubeEnergy
import Navier.Stokes3Analytic.BaseTail
import Navier.Stokes3Analytic.ChildTail
import Navier.Stokes3Analytic.TubeBarrier
import Navier.Stokes3Analytic.DefectRecord
import Navier.Stokes3Analytic.DefectSpec
import Navier.Stokes3Analytic.DefectRef
import Navier.Stokes3Analytic.DefectRefSound
import Navier.Stokes3Analytic.DefectLimb
import Navier.Stokes3Analytic.DefectLimbSound
import Navier.Stokes3Analytic.DefectFast
import Navier.Stokes3Analytic.DefectFastLoop
import Navier.Stokes3Analytic.DefectFastSlots
import Navier.Stokes3Analytic.DefectFastSound
import Navier.Stokes3Analytic.DefectAll
import Navier.Stokes3Analytic.DefectAllSound
import Navier.Stokes3Analytic.DefectCurve
import Navier.Stokes3Analytic.DefectBridge
import Navier.Stokes3Analytic.DefectBounds
import Navier.Stokes3Analytic.DefectBoundsSound
import Navier.Stokes3Analytic.TubeRecords
import Navier.Stokes3Analytic.CoerciveTransfer
import Navier.Stokes3Analytic.DefectAnchors
import Navier.Stokes3Analytic.DefectAnchorsSound
import Navier.Stokes3Analytic.DecayCentre
import Navier.Stokes3Analytic.DecayAnchors
import Navier.Stokes3Analytic.TubeVerdict
import Navier.Stokes3Analytic.TubeVerdictSound
import Navier.Stokes3Analytic.TubeEnvelope
import Navier.Stokes3Analytic.TubeReplay
import Navier.Stokes3Analytic.TubeReplaySound
import Navier.Stokes3Analytic.TubeHandoff
import Navier.Stokes3Analytic.TubeExact
import Navier.Stokes3Analytic.TubeExists
import Navier.Stokes3Analytic.FixtureGlobal
import Navier.Stokes3Analytic.RecordRows
import Navier.Stokes3Analytic.FixtureDatum
import Navier.Stokes3Analytic.SpaceShift
import Navier.Stokes3Analytic.FixturePhysical
import Navier.Stokes3Analytic.CentreFacts
import Navier.Stokes3Analytic.CentreFactsSound
import Navier.Stokes3Analytic.CentreResid
import Navier.Stokes3Analytic.CentreResidSound
import Navier.Stokes3Analytic.FixtureCertified
import Navier.Stokes3Analytic.Class
import Navier.Stokes3Analytic.Bilinear
import Navier.Stokes3Analytic.Mild
import Navier.Stokes3Analytic.Local
import Navier.Stokes3Analytic.Gluing
import Navier.Stokes3Analytic.Majorant
import Navier.Stokes3Analytic.Regularity
import Navier.Stokes3Analytic.Dissipation
import Navier.Stokes3Analytic.Error
import Navier.Stokes3Analytic.Pressure
import Navier.Stokes3Analytic.Trace
import Navier.Stokes3Analytic.Lattice
import Navier.Stokes3Analytic.Physical
import Navier.Stokes3Analytic.Reality
import Navier.Stokes3Analytic.RealBounds
import Navier.Stokes3Analytic.Momentum
import Navier.Stokes3Analytic.Spectrum
import Navier.Stokes3Analytic.Field
import Navier.Stokes3Analytic.Kernel
import Navier.Stokes3Analytic.Replay
import Navier.Stokes3Analytic.N4Record
import Navier.Stokes3Analytic.Norming
import Navier.Stokes3Analytic.Moment
import Navier.Stokes3Analytic.Global
import Navier.Stokes3Analytic.Uniqueness
import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.GevreyEnergy
import Navier.Stokes3Analytic.EnergyBasis
import Navier.Stokes3Analytic.FiniteAmplitude.EndpointControls
import Navier.Stokes3Analytic.FiniteAmplitude.EnergyControls
import Navier.Stokes3Analytic.FiniteAmplitude.FixedPointBounds
import Navier.Stokes3Analytic.FiniteAmplitude.HalfShift
import Navier.Stokes3Analytic.FiniteAmplitude.Principal
import Navier.Stokes3Analytic.FiniteAmplitude.StrainTensor
import Navier.Stokes3Analytic.TransientGain.Controls
import Navier.Stokes3Analytic.TransientGain.PeakReadout
import Navier.Stokes3Analytic.TransientGain.Selected
import Navier.Stokes3Analytic.LongWaveShear.Passive
import Navier.Stokes3Analytic.LongWaveShear.Repeated
import Navier.Stokes3Analytic.LongWaveSign.Perturbation
import Navier.Stokes3Analytic.FiniteWaveResponse.Principal
import Navier.Stokes3Analytic.Reference.FinitePath
import Navier.Stokes3Analytic.Reference.Hermite
import Navier.Stokes3Analytic.Reference.Residual
import Navier.Stokes3Analytic.Reference.DegreeTwoCaps
import Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue
import Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights
import Navier.Stokes3Analytic.Reference.DegreeTwoTaylor
import Navier.Stokes3Analytic.Reference.DegreeTwoPhase
import Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow
import Navier.Stokes3Analytic.Reference.DegreeTwoSine
import Navier.Stokes3Analytic.Reference.PrescribedCosines
import Navier.Stokes3Analytic.Reference.FinitePressureNormal
import Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial
import Navier.Stokes3Analytic.Reference.Supplier
import Navier.Stokes3Analytic.Reference.SignedBounds
import Navier.Stokes3Analytic.Reference.Parallel
import Navier.Stokes3Analytic.Reference.PhaseTransfer
import Navier.Stokes3Analytic.Reference.RealContinuation
import Navier.Stokes3Analytic.Observation.AbsolutePatchReplayLink
import Navier.Stokes3Analytic.Observation.AbsolutePatchSineFrame
import Navier.Stokes3Analytic.Observation.HeatReal
import Navier.Stokes3Analytic.Observation.HeatSigned
import Navier.Stokes3Analytic.Observation.HeatRow
import Navier.Stokes3Analytic.Observation.HeatRowPhase
import Navier.Stokes3Analytic.Observation.HeatRowBins
import Navier.Stokes3Analytic.Observation.HeatRowReference
import Navier.Stokes3Analytic.Observation.HeatRowSigned
import Navier.Stokes3Analytic.Observation.HeatRowDefect
import Navier.Stokes3Analytic.Observation.HeatRowReal
import Navier.Stokes3Analytic.Observation.HeatMixed
import Navier.Stokes3Analytic.Observation.HeatMixedBounds
import Navier.Stokes3Analytic.Observation.HeatMixedTerminal
import Navier.Stokes3Analytic.Observation.HeatMixedProjectedTerminal
import Navier.Stokes3Analytic.Observation.MixedScan
import Navier.Stokes3Analytic.Observation.PolynomialNormal
import Navier.Stokes3Analytic.Observation.FinitePolynomialNormal
import Navier.Stokes3Analytic.Observation.FinitePolynomialExistence
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal
import Navier.Stokes3Analytic.Observation.DegreeTwoArchivedWords
import Navier.Stokes3Analytic.Observation.DegreeTwoPrimaryComparison
import Navier.Stokes3Analytic.PrescribedPressure
import Navier.Stokes3Analytic.ExactCentre
import Navier.Stokes3Analytic.KolmogorovGlobal
import Navier.Stokes3Analytic.Beltrami
import Navier.Stokes3Analytic.ABCGlobal
import Navier.Stokes3Analytic.WeakStrongDefs
import Navier.Stokes3Analytic.WeakStrong
import Navier.Stokes3Analytic.WeakStrongFixture
import Navier.Stokes3Analytic.ClassicalSolution
import Navier.Stokes3Analytic.FixtureClassical

/-! Analytic-class continuation lane for the three-dimensional periodic Stokes fixture:
scalar closed-interval continuation, the analytic Fourier class and its completeness, the
algebraic bilinear estimate, the heat-bilinear Duhamel term and the local mild solution by
Banach's fixed point theorem, existence through a closed interval by gluing local
solutions under a restart hypothesis schema, integral majorants to Dini slopes with the
heat-mass inequality, integrated first-moment regularity of the Picard sequence, and the
per-mode Duhamel inequality with the integrated dissipation bound, and the error integral
majorant against a reference path that discharges the Dini step of the restart chain, and the
pressure of the convection pair with its complex and real coefficient-norm bounds, and the
observation bridge bounding the patch traction difference by the terminal radius, and lattice
invariance of mild solutions with the gap embedding behind the bridge's gap rows, and the
identification of the Fourier traction with the patch integral of the reconstructed stress,
and the reality of the pressure, the reconstructed fields and the traction of real coefficients,
and the real-valued integrated first and second moment bounds of any continuous solenoidal
mild solution, and the momentum balance of the reconstructed fields with the reconstructed
pressure, and the lattice sums with the uniform majorant that closes the momentum balance for
class paths, and Fourier inversion on the period box with the uniqueness of the pressure on
fields, and the convection kernel bilinear estimate whose factor `C` generalises the
continuation contract, and the kernel replay of a finite continuation record with the N4
record checked in the kernel, and the kernel sampling norming factor `sqrt(m/(m - 2n))` with its
vector and tensor-box extension, and the negative Fourier moment with its gap rows, moment
inequalities and constant-one bilinear bound, and the forced negative-moment global trap with the
half-line mild solution it yields and its scaled module instance, and the radius transfer
of paths with the uniqueness of the certified solution among solenoidal mild competitors continuous
into the unweighted Wiener space, and the energy form of a finite centre
with the `H₀/2` strain bound, the Schur completion and coercivity of the energy form on all
admissible fields from a finite positive semidefinite Schur matrix, and the integer
transverse basis with the sine-row centre, the span hypothesis and the Schur matrix as a polynomial
in `pi` with rational coefficient matrices, with its projected cross Gram,
and the finite signed Fourier reference reconstructed from original Hermite rows, with its
physical-time residual, complete convolution carrier and finite cell bounds. The continuation
consumers yield terminal analytic error. The real-factor lane propagates the nonlinear and
finite defect sources to the terminal time to bound the two tangential viscous components and
the normal traction component.

The energy-certificate lane includes the kernel replay of a signed Schur witness, dense and by sparse row incidences, with the
coercivity of the translated datum at `7/20` and the gates of the frozen-centre candidate,
and the cubic scalar comparison of the energy trap with the energy
identity along mild solutions, the convection cancellation and the perturbation identity, decay
and trap of Theorem G's energy leg, and the output-frequency heat estimate with
the analytic tail barrier of Theorem G (steps G1, G3, G4), and Theorem G itself, the global trap
around a finite centre with its unique half-line solution, and the moving-centre energy envelope
of Theorem M′ along a finite piecewise differentiable reference with its node recurrence
and the upper Dini bounds for the diffusion-absorbed base tail and
the support-gap child tail, the first-contact barrier of the tube, and the decoded Bernstein
reference record with the per-cell specification of its defect bound and the reference checker
proved sound against it (route B), the reference curve that the record encodes, and the bound of
its strong defect by the per-cell specification with the moving-centre envelope around it, and
the first-contact barrier of the tube stated over those records, with the coercivity transfer
between centres and the native distance check to the decay anchors, and the per-cell coercivity along the curve
from the decay anchors' records, and the rational enclosures of the exponential with the native
conversion constant of the tube, and the closed-form envelopes of a tube cell with their finite
guard, and the native replay of the tube that makes the production tube a theorem from native
verdicts, with its handoff to Theorem G, and the tube at the exact radius on partial solutions
with the solution on the tube by continuation, glued with Theorem G into the global solution of
the fixture, from the record's datum with its rows admitted in Lean, and translated in space to
the physical datum, and the kernel checks of the steady centre's lattice
support, frequency band, analytic mass and endpoint mismatch, with the native residual check that
completes the centre facts of the handoff, and the fixture's global solution on record verdicts
alone. -/
