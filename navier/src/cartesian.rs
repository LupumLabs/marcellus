//! Discrete transport, projection and incompressible flow on Cartesian grids.
//!
//! Available with the `simulation` feature.
//!
//! ## Operators and boundaries
//!
//! - [`Grid2`] allows periodic or insulated boundaries on each axis. For
//!   [`Diffusion2`], [`CellAmounts::rhs`] shares each interior or periodic
//!   transfer. Amounts and their rates are per unit of omitted depth, for
//!   example mol/m and mol/(m·s). [`Projection2`] uses zero exterior normal
//!   velocity on insulated boundaries. Build [`HaarLayout2`] from the source
//!   operator's [grid borrow](Diffusion2::grid). [`HaarLayout2::analyze`] then
//!   produces a complete scalar Haar pyramid and borrows the source amounts.
//! - [`Channel2`] is periodic in X with stationary no-slip walls in Y. It
//!   supplies [viscous acceleration](ChannelVelocity::viscous) and checks
//!   a supplied backward-Euler pair through [`ChannelState::prepare`].
//! - [`PeriodicStokes3`] uses a fully periodic staggered [`Grid3`].
//!   [`StokesState3::prepare`] solves a coupled backward-Euler Stokes step.
//!   Nonlinear transport is available as [explicit donor-cell advection with a
//!   backward-Euler solve](StokesState3::prepare_momentum_transport),
//!   [centered backward Euler](StokesState3::prepare_centered_transport), or
//!   [centered Radau IIA](StokesState3::prepare_radau_transport).
//! - [`ChannelStokes3`] has a compact staggered layout, periodic in X and Z
//!   with stationary no-slip walls in Y. It solves coupled linear Stokes steps
//!   with [backward Euler](ChannelState3::prepare_backward_euler) or
//!   [Radau IIA](ChannelState3::prepare_radau). The centered nonlinear variants
//!   are [`ChannelState3::prepare_centered_backward_euler`] and
//!   [`ChannelState3::prepare_centered_radau`].
//!
//! Radau IIA uses a two-stage, third-order tableau with forces sampled at
//! one-third of the timestep and at the endpoint. Before preparing a step,
//! use [`StokesState3::radau_stage_times`] or pass [`ChannelMethod3::RadauIIA`]
//! to [`ChannelState3::stage_times`] to compute the prospective sampling times
//! from the current time and proposed timestep. Preparation checks the clock
//! error against the step limits. For the times recorded by a prepared or
//! committed step, see [`RadauTransport3Receipt::times`], [`ChannelReceipt3::times`]
//! or [`ChannelTransportReceipt3::times`].
//!
//! Flow solves use kinematic viscosity in m²/s and body acceleration in m/s².
//! The channel and periodic Stokes pressures are kinematic pressures in m²/s².
//! The [`PressurePotential`] from a 2D projection is a velocity-correction
//! potential in m²/s.
//!
//! ## Preparing and committing
//!
//! Projection and step preparation borrow the field or state mutably. Inspect
//! the candidate and its evidence through the preparation, then consume it
//! with `commit` to install that candidate. Drop it to cancel installation.
//! A committed flow step retains its source as the previous frame. A Radau
//! receipt also exposes the intermediate stage. During a 3D solve,
//! [`Stokes3Cancellation`] or [`ChannelCancellation3`] can request cooperative
//! cancellation through the work budget. Spent work stays charged.
//!
//! ## Diagnostics and certificates
//!
//! Projection and 3D solve receipts report measured finite-grid quantities such
//! as divergence and momentum residual. Continuum and trajectory accuracy
//! require additional spatial and temporal error estimates.
//!
//! - [`ChannelStep::check`] tests velocity and kinematic-pressure RMS tolerances
//!   for a nominal backward-Euler or fixed-step BDF2 model under the coercivity
//!   premises in [`ChannelStepCertificate`]. The caller supplies correctly
//!   spaced history. [`FaceGradient::certify_defect`] checks a weighted defect
//!   claim for the stored face gradient.
//! - [`PreparedStokes3::momentum_squares`] starts an exact traversal to sum the
//!   unweighted squares of the prepared backward-Euler momentum rows scaled
//!   by the timestep.
//!   [`StaggeredStress3::patch_traction`] encloses the patch integral of the
//!   strict-band finite stress reconstruction in m⁴/s², with mean-zero pressure.
//! - [`check_reference_residual`] checks bounds for a prescribed periodic
//!   reference curve and its residual. [`RowBridge::new`] combines a matching
//!   continuation and observation rows to bound terminal sharp-patch traction
//!   error relative to the reference, with [`SupplierEvidence::Conditional`].
//!   [`AbsolutePatchReference`] supplies a component box for the terminal
//!   reference velocity in the physical frame with mean-zero pressure
//!   `pi(v) + P`. [`AbsolutePatchEnclosure::attach_rows`] binds that box to
//!   the corresponding target-reference error bound.
//! - [`verify_rt0_repair`] checks a Raviart–Thomas flux repair on a fixed patch.
//!   [`verify_rt0_gap`] checks a duality gap for fluxes with matching normals on a
//!   certified balanced quadtree.

mod channel;
mod channel3;
mod clock;
mod diffusion;
mod grid3;
mod hanging_face;
mod rt0_episode;
mod rt0_mesh;
mod rt0_repair;
mod stokes3;
#[cfg(test)]
mod tests;
mod wavelet;

pub use stokes3::{ABSOLUTE_PATCH_SIGNED_MODES, AbsolutePatchEnclosure, AbsolutePatchReference};
pub use stokes3::{ROW_WORK, RowBridge, RowPlan, RowSupCertificate};

pub use channel::{
    Channel2, ChannelCheckBudget, ChannelCheckConclusion, ChannelCheckError, ChannelCheckLimits,
    ChannelEndpoint, ChannelEndpointPressure, ChannelError, ChannelHistory, ChannelMomentumWitness,
    ChannelStage, ChannelState, ChannelStep, ChannelStepCertificate, ChannelStepError,
    ChannelStepEvidence, ChannelStepOutcome, ChannelStepPolicy, ChannelStepProposal,
    ChannelStepReceipt, ChannelVelocity, ChannelWall, PreparedChannelStep, ViscousAcceleration,
    ViscousReceipt,
};
pub use channel3::{
    AccuracyRowBudget3, ChannelAcceleration3, ChannelBudget3, ChannelCancellation3, ChannelCost3,
    ChannelDiagnostics3, ChannelError3, ChannelFaceInfo3, ChannelForcing3, ChannelFrame3,
    ChannelLimits3, ChannelMethod3, ChannelOutcome3, ChannelPair3, ChannelPressure3,
    ChannelQuantity3, ChannelReceipt3, ChannelSide3, ChannelStageDiagnostics3, ChannelStageWork3,
    ChannelState3, ChannelStokes3, ChannelTimes3, ChannelTransportCost3,
    ChannelTransportDiagnostics3, ChannelTransportError3, ChannelTransportIteration3,
    ChannelTransportLimits3, ChannelTransportOutcome3, ChannelTransportQuantity3,
    ChannelTransportReceipt3, ChannelTransportRefinement3, ChannelTransportStageDiagnostics3,
    ChannelTransportStageWork3, ChannelTransportWork3, ChannelVelocity3, ChannelWork3,
    CompleteStageMomentumSquares3, PreparedChannel3, PreparedChannelTransport3,
    StageMomentumSquares3, StageMomentumSquares3Error, StageMomentumSquares3Outcome,
};
pub use diffusion::{AmountRates, CellAmounts, Diffusion2, DiffusionError};
pub use grid3::{Axis3, Face3, Grid3, Grid3Error};
pub use hanging_face::{
    HangingFaceFluxEnclosure, HangingFaceFluxInterval, HangingFaceFluxSign, HangingFaceNormal,
    HangingFaceObservationWidth, HangingFacePairingInterval, HangingFacePressureAverages,
    HangingFacePressureInterval, HangingFaceSymmetricWitness, enclose_hanging_face_flux,
};
#[doc(inline)]
pub use navier_core::{Axis, Boundary, Face, Grid2, GridError, GridLimits};
#[doc(inline)]
pub use navier_core::{
    CellDivergence, CertifiedGradientDefect, FaceGradient, FaceVelocity, GradientDefectClaim,
    GradientDefectError, GradientDefectWitness, GradientWalkStep, PreparedProjection,
    PressurePotential, Projection2, ProjectionBudget, ProjectionError, ProjectionLimits,
    ProjectionOutcome, ProjectionReceipt, ProjectionStage,
};
pub use rt0_episode::{
    RT0_AMOUNT_WORD_SCALE, Rt0Amounts, Rt0CloseError, Rt0CloseRefusal, Rt0Closed, Rt0Episode,
    Rt0EpisodeCut, Rt0EpisodeInput, Rt0EpisodeProgress, Rt0EpisodeState, Rt0Event, Rt0FineSources,
    Rt0Forecast, Rt0Guard, Rt0GuardEvidence, Rt0GuardRefusal, Rt0ReopenRefusal, Rt0StartError,
    Rt0StartRefusal, Rt0StepRefusal, Rt0Threshold, Rt0Window, Rt0Work, close_rt0_event,
    forecast_rt0_window, narrow_rt0_guard, reopen_rt0_episode, start_rt0_episode, step_rt0_episode,
};
pub use rt0_mesh::{
    CertifiedRt0Gap, RT0_MESH_CAPACITY, RT0_MESH_MAX_DEPTH, Rt0GapBudget, Rt0GapRefusal,
    Rt0GapRequest, Rt0LeafDual, Rt0LeafProblem, Rt0MeshCell, Rt0MeshInput, Rt0MeshLeaf,
    Rt0MeshRefusal, Rt0Quadtree, Rt0Side, Rt0SideClaim, Rt0SideClaims, Rt0Traces,
    certify_rt0_quadtree, verify_rt0_gap,
};
pub use rt0_repair::{
    CertifiedRt0Repair, RT0_FACTOR_SCALE, RT0_SQUARED_MISMATCH_DENOMINATOR,
    RT0_WITNESS_SCORE_DENOMINATOR, RT0_WORD_SCALE, Rt0Faces, Rt0Patch, Rt0PatchData,
    Rt0RepairBudget, Rt0RepairRefusal, Rt0RepairRequest, Rt0WeakWitness, verify_rt0_repair,
};
pub use stokes3::{
    AnchorControl, AnchorNorm, CentreId, CentreRow, CertifiedAnchor, CoercivityCertificate,
    DECAY_ANCHORS, DYADIC_BITS, DecayAnchor, Dyadic, ENERGY_BOX_WORK, ENERGY_CENTRE_ROWS,
    ENERGY_HIGH_PAIRS, ENERGY_LEVEL_CAP, ENERGY_PAIRS, EnergyCentre, EnergyCentreDefect,
    EnergyCutoff, EnergyMatrices, LEAN_ROOT_BITS, ParitySector, ReferenceDecay,
    ReferenceDecayCertificate, SchurWitness, TransverseBasis, check_energy_coercivity,
    lean_coercivity_region,
};
pub use stokes3::{
    AxisPressure3, BridgeMultipliers, CERTIFICATE_LIMBS, CONTINUATION_TAYLOR_BITS,
    CONTINUATION_TAYLOR_ORDER, CandidateWords, CentreBound, CentreJudgment, CentreVerdict,
    CertificateRational, CertificateRefusal, CertifiedQuantity, ContinuationChain,
    ContinuationRecord, ContinuationRestart, ContinuationSubstep, ConvectionFactor,
    DiscriminatorEntry, DiscriminatorSummary, Dominance, ExactDecimal, FieldClass,
    ForcingConvention, FrameworkLabel, GaugeRule, LatticeGapCertificate, MeasuredCost,
    OPERAND_BITS, ObservationBridge, PressureMultiplierCertificate, ProblemId, SharpSurface3,
    SupplierEvidence, SupportId, SupportLattice, SurfaceId, TerminalJudgment, TerminalMode3,
    TerminalProblem3, TerminalVerdict, TractionTolerance, TruthEnclosure, check_angular_pressure,
    check_continuation_substep, check_finite_amplitude_gain, check_lattice_gap, compare_terminal,
};
pub use stokes3::{
    BERNSTEIN_CELL_CAP, BERNSTEIN_DEGREE, BERNSTEIN_RECORD_BYTES, BERNSTEIN_RECORD_MAGIC,
    BERNSTEIN_RECORD_VERSION, BERNSTEIN_SCHEMA, BernsteinBound, BernsteinBounds, BernsteinCell,
    BernsteinCodecDefect, BernsteinContinuity, BernsteinDefect, BernsteinDefectCell,
    BernsteinDefectCertificate, BernsteinDefectSums, BernsteinDefectTerm, BernsteinReference,
    BernsteinReferenceCertificate, BernsteinReferenceData, ControlScale, DEFECT_OUTPUT_ROWS,
    DEFECT_PAIR_WORK, PHYSICAL_SUPPORT_CAP, PHYSICAL_SUPPORT_RADIUS, PHYSICAL_SUPPORT_ROWS,
    PackingDefect, PhysicalSupport, PhysicalSupportDefect, PhysicalSupportId,
    check_bernstein_defect,
};
pub use stokes3::{
    BoxCoefficient, FoldedSpectrum, NATIVE_GRID, NativeNormingFactor, ScreenNativeStatus,
    ScreenTorusStatus, SupplierFlags, SupremumBoxPolynomial, SupremumCoefficient, SupremumInterval,
    SupremumScalar, SymmetricRow, fold_symmetric_rows,
};
pub use stokes3::{
    CENTRE_PAIR_WORK, CENTRE_SUPPORT_CAP, CentreBounds, CentreCertificate, ChainDesign,
    EndpointMismatch, HandoffDesign, SteadyCentre, TerminalChainCertificate, check_terminal_chain,
};
pub use stokes3::{
    CONVECTION_TAIL_INTERVALS, ConvectionKernelCertificate, ConvectionKernelOperands,
    KernelEnclosure, check_convection_kernel,
};
pub use stokes3::{
    CellValues, ConversionConstant, ConversionConstants, DataBall, ForcingShift, GuardProfile,
    HandoffReport, HandoffTarget, InitialError, SuppliedConversion, TUBE_CELL_CAP,
    TUBE_CONVERSION_WORK, TailEnvelopeCell, TubeCertificate, TubeDesign, TubeGate, TubeInputs,
    TubeParameters, TubeRegion, TubeReport, TubeSource, check_tube,
};
pub use stokes3::{
    CenteredEnstrophy3, CenteredTransport3Cost, CenteredTransport3Diagnostics,
    CenteredTransport3Error, CenteredTransport3Iteration, CenteredTransport3Limits,
    CenteredTransport3Outcome, CenteredTransport3Quantity, CenteredTransport3Receipt,
    CenteredTransport3Stage, CenteredTransport3Work, CompleteMomentumSquares3, FaceAcceleration3,
    FaceVelocity3, KinematicPressure3, MomentumEnstrophy3, MomentumRow3, MomentumSquares3,
    MomentumSquares3Error, MomentumSquares3Outcome, MomentumTransport3Diagnostics,
    MomentumTransport3Error, MomentumTransport3Limits, MomentumTransport3Outcome,
    MomentumTransport3Quantity, MomentumTransport3Receipt, MomentumTransport3Stage,
    MomentumTransport3Work, PeriodicStokes3, PreparedCenteredTransport3,
    PreparedMomentumTransport3, PreparedRadauTransport3, PreparedStokes3,
    RadauEndpointDerivativeDivergence3, RadauTransport3Cost, RadauTransport3Diagnostics,
    RadauTransport3Error, RadauTransport3Forcing, RadauTransport3Intermediate,
    RadauTransport3Iteration, RadauTransport3Limits, RadauTransport3Outcome,
    RadauTransport3Quantity, RadauTransport3Receipt, RadauTransport3Stage,
    RadauTransport3StageWork, RadauTransport3Times, RadauTransport3Work, StaggeredStress3,
    Stokes3Budget, Stokes3Cancellation, Stokes3Diagnostics, Stokes3EnergyBalance,
    Stokes3EnergyMeasurement, Stokes3Error, Stokes3Limits, Stokes3Outcome, Stokes3Quantity,
    Stokes3Receipt, Stokes3Stage, Stokes3Work, StokesFrame3, StokesState3, Stress3Balance,
    Stress3Error, Stress3Force, Stress3Stage,
};
pub use stokes3::{
    ComplexCoefficient, PositiveRepresentative, SUPREMUM_PRECISION_BITS, ScreenJudgment,
    ScreenPhysicalStatus, ScreenVerdict, SupremumPolynomial, SupremumRoom, SupremumRoomProvenance,
    SupremumScreens,
};
pub use stokes3::{
    ExactRational3, InitialPressure3, InitialPressure3Error, InitialPressureCosine3,
    InitialPressureInterval3, InitialPressureTraction3, InitialSineMode3, initial_pressure3,
};
pub use stokes3::{FINITE_WAVE_SCALE, FiniteWaveDecision, FiniteWaveOperands, check_finite_wave};
pub use stokes3::{
    HERMITE, REFERENCE_SCHEMA, REFERENCE_TIME_DEGREE, ReferenceBound, ReferenceCell,
    ReferenceCellBounds, ReferenceCertificate, ReferenceContinuity, ReferenceCurve, ReferenceData,
    ReferencedChain, check_reference_cells, reference_modes,
};
pub use stokes3::{
    PatchOrientation3, PatchTraction3, PatchTraction3Component, PatchTraction3Cost,
    PatchTraction3Error, PatchTraction3Limits, PatchWeight3, PeriodicPatch3, RationalTurn3,
    TurnSpan3,
};
pub use stokes3::{
    RESIDUAL_TIME_DEGREE, ReferenceResidualBounds, ReferenceResidualCell,
    ReferenceResidualCertificate, check_reference_residual,
};
pub use stokes3::{
    SYNTHESIS_GRID_BITS, SynthesisPlan, SynthesisPlanRefusal, SynthesisRefusal, synthesise_chain,
};
pub use wavelet::{
    HaarBand2, HaarCoefficients2, HaarDetail2, HaarError, HaarLayout2, HaarLimits,
    HaarReconstruction2, HaarRoundTrip, HaarStage,
};
