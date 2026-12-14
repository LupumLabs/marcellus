//! Exact comparison of returned terminal traction words with a truth supplier.
//!
//! This is the trusted consumer boundary of a terminal sharp-traction
//! certificate. It binds a [`TerminalProblem3`] and a [`SharpSurface3`] by
//! canonical identity, decodes returned binary64 words exactly, and judges
//! them against one of two distinct operand kinds: a [`TruthEnclosure`]
//! (finite box plus one ball) through [`compare_terminal`], or a [`CentreBound`]
//! through [`CentreBound::judge`]. A verdict carries the
//! [`SupplierEvidence`] of its supplier.
//! [`AbsolutePatchReference`] prepares exact convective and prescribed pressure
//! for an admitted sine reference. Its checked box binds one patch and can
//! attach the same reference's [`RowBridge`] radius through
//! [`AbsolutePatchEnclosure::attach_rows`].
//!
//! [`check_continuation_substep`] and [`ContinuationChain`] check the scalar records of a
//! fixed-radius continuation, and [`ObservationBridge`] turns its terminal
//! radius into a traction ball, consumed by [`TruthEnclosure::from_bridge`].
//! [`check_angular_pressure`] checks the finite part of the angular pressure
//! theorem on a [`SupportLattice`], and [`BridgeMultipliers`] carries its
//! multipliers into the bridge. [`DiscriminatorEntry`] records a ball with its
//! measured cost. The angular certificate and its bridge multipliers carry
//! `Conditional` evidence pending a proof of the angular `8/5` estimate
//! and linkage of the Rust checks to its premises.
//!
//! [`synthesise_chain`] derives the substep operands of a chain from a
//! [`ReferenceResidualCertificate`] and a [`SynthesisPlan`], and checks them
//! as any supplied chain.
//!
//! [`check_convection_kernel`] bounds the convection kernel on the lattice,
//! and [`ConvectionFactor::from_certificate`] carries the bound into the
//! substep rate.
//!
//! [`SupremumScreens`] bound `sup ||G||` of a real vector trigonometric
//! [`SupremumPolynomial`] by an exact RMS lower and two outward triangle
//! uppers, and judge them against a [`SupremumRoom`]; box spectra
//! ([`SupremumBoxPolynomial`]) enter the same screens, and the verdict
//! carries a full-torus and a native [`ScreenPhysicalStatus`].
//!
//! [`check_energy_coercivity`] certifies `Q_z(w) >= alpha ||w||_2^2` for the
//! energy form at a frozen [`EnergyCentre`] on the mean-zero module space, from
//! an [`EnergyCutoff`], the enclosed [`EnergyMatrices`] of both parity
//! sectors and a supplier [`SchurWitness`] per sector.
//!
//! [`BernsteinReference`] admits a packed Bernstein sine reference on the
//! [`PhysicalSupport`] `q <= N_v` to a horizon `b >= T`, and
//! [`BernsteinReference::certify`] bounds its per-cell norms by convexity;
//! [`check_bernstein_defect`] bounds its physical `L^2` defect per cell.
//! [`ReferenceDecay`] certifies the energy form along it at a rate `a` from
//! anchored coercivity certificates and an `H_0` transfer bound.
//!
//! [`SteadyCentre`] bounds the residual, analytic mass and datum distance of
//! a finite steady centre, [`CentreCertificate`] binds them to its
//! [`CoercivityCertificate`], [`EndpointMismatch`] compares the reference's
//! endpoint with it, and [`check_terminal_chain`] derives the handoff and
//! checks the tube between them, with the reference's decay certificate.

mod absolute_patch;
mod arithmetic;
mod bernstein;
mod centre;
mod chain;
mod continuation;
mod decimal;
mod dyadic;
mod energy;
mod finite_wave;
mod gain;
mod identity;
mod ledger;
mod observation;
#[cfg(test)]
mod patch_pressure;
mod pressure;
mod problem;
mod reference;
mod support;
mod supremum;
mod surface;
mod tube;
mod verdict;
mod words;

mod convection;

pub use absolute_patch::{
    ABSOLUTE_PATCH_SIGNED_MODES, AbsolutePatchEnclosure, AbsolutePatchReference,
};
pub use arithmetic::{CERTIFICATE_LIMBS, CertificateRational, OPERAND_BITS};
pub use bernstein::{
    BERNSTEIN_CELL_CAP, BERNSTEIN_DEGREE, BERNSTEIN_RECORD_BYTES, BERNSTEIN_RECORD_MAGIC,
    BERNSTEIN_RECORD_VERSION, BERNSTEIN_SCHEMA, BernsteinBound, BernsteinBounds, BernsteinCell,
    BernsteinCodecDefect, BernsteinContinuity, BernsteinDefect, BernsteinDefectCell,
    BernsteinDefectCertificate, BernsteinDefectSums, BernsteinDefectTerm, BernsteinReference,
    BernsteinReferenceCertificate, BernsteinReferenceData, ControlScale, DEFECT_OUTPUT_ROWS,
    DEFECT_PAIR_WORK, PHYSICAL_SUPPORT_CAP, PHYSICAL_SUPPORT_RADIUS, PHYSICAL_SUPPORT_ROWS,
    PackingDefect, PhysicalSupport, PhysicalSupportDefect, check_bernstein_defect,
};
pub use centre::{
    CENTRE_PAIR_WORK, CENTRE_SUPPORT_CAP, CentreBounds, CentreCertificate, EndpointMismatch,
    SteadyCentre,
};
pub use chain::{ChainDesign, HandoffDesign, TerminalChainCertificate, check_terminal_chain};
pub use continuation::{
    CONTINUATION_TAYLOR_BITS, CONTINUATION_TAYLOR_ORDER, ContinuationChain, ContinuationRecord,
    ContinuationRestart, ContinuationSubstep, ConvectionFactor, check_continuation_substep,
};
pub use decimal::ExactDecimal;
pub use dyadic::{DYADIC_BITS, Dyadic};
pub use energy::{
    AnchorControl, AnchorNorm, CentreRow, CertifiedAnchor, CoercivityCertificate, DECAY_ANCHORS,
    DecayAnchor, ENERGY_BOX_WORK, ENERGY_CENTRE_ROWS, ENERGY_HIGH_PAIRS, ENERGY_LEVEL_CAP,
    ENERGY_PAIRS, EnergyCentre, EnergyCentreDefect, EnergyCutoff, EnergyMatrices, LEAN_ROOT_BITS,
    ParitySector, ReferenceDecay, ReferenceDecayCertificate, SchurWitness, TransverseBasis,
    check_energy_coercivity, lean_coercivity_region,
};
pub use finite_wave::{
    FINITE_WAVE_SCALE, FiniteWaveDecision, FiniteWaveOperands, check_finite_wave,
};
pub use gain::check_finite_amplitude_gain;
pub use identity::CentreId;
pub use identity::PhysicalSupportId;
pub use identity::{ProblemId, SupportId, SurfaceId};
pub use ledger::{
    CertifiedQuantity, DiscriminatorEntry, DiscriminatorSummary, Dominance, FrameworkLabel,
    MeasuredCost,
};
pub use observation::{BridgeMultipliers, ObservationBridge};
pub use observation::{ROW_WORK, RowBridge, RowPlan, RowSupCertificate};
pub use pressure::{
    LatticeGapCertificate, PressureMultiplierCertificate, check_angular_pressure, check_lattice_gap,
};
pub use problem::{
    AxisPressure3, FieldClass, ForcingConvention, GaugeRule, TerminalMode3, TerminalProblem3,
};
pub use reference::{
    HERMITE, REFERENCE_SCHEMA, REFERENCE_TIME_DEGREE, ReferenceBound, ReferenceCell,
    ReferenceCellBounds, ReferenceCertificate, ReferenceContinuity, ReferenceCurve, ReferenceData,
    ReferencedChain, check_reference_cells, reference_modes,
};
pub use support::SupportLattice;
pub use supremum::{
    BoxCoefficient, BoxPolynomial as SupremumBoxPolynomial, Coefficient as SupremumCoefficient,
    FoldedSpectrum, Interval as SupremumInterval, NATIVE_GRID, NativeStatus as ScreenNativeStatus,
    NormingFactor as NativeNormingFactor, Scalar as SupremumScalar, SupplierFlags, SymmetricRow,
    TorusStatus as ScreenTorusStatus, fold_symmetric_rows,
};
pub use supremum::{
    ComplexCoefficient, PhysicalStatus as ScreenPhysicalStatus, Polynomial as SupremumPolynomial,
    PositiveRepresentative, Room as SupremumRoom, RoomProvenance as SupremumRoomProvenance,
    SUPREMUM_PRECISION_BITS, ScreenJudgment, ScreenVerdict, Screens as SupremumScreens,
};
pub use surface::SharpSurface3;
pub use tube::{
    CellValues, ConversionConstant, ConversionConstants, DataBall, ForcingShift, GuardProfile,
    HandoffReport, HandoffTarget, InitialError, SuppliedConversion, TUBE_CELL_CAP,
    TUBE_CONVERSION_WORK, TailEnvelopeCell, TubeCertificate, TubeDesign, TubeGate, TubeInputs,
    TubeParameters, TubeRegion, TubeReport, TubeSource, check_tube,
};
pub use verdict::{
    CentreBound, CentreJudgment, CentreVerdict, SupplierEvidence, TerminalJudgment,
    TerminalVerdict, TractionTolerance, TruthEnclosure, compare_terminal,
};
pub use words::CandidateWords;

pub use convection::{
    CONVECTION_TAIL_INTERVALS, ConvectionKernelCertificate, ConvectionKernelOperands,
    KernelEnclosure, check_convection_kernel,
};

pub use reference::{
    RESIDUAL_TIME_DEGREE, ReferenceResidualBounds, ReferenceResidualCell,
    ReferenceResidualCertificate, check_reference_residual,
};

pub use continuation::{
    SYNTHESIS_GRID_BITS, SynthesisPlan, SynthesisPlanRefusal, SynthesisRefusal, synthesise_chain,
};

use super::Axis3;
use pressure::{PRESSURE_BOX, PRESSURE_TAYLOR_ORDER, PRESSURE_WORK};
use support::SUPPORT_ORDER;

use convection::CONVECTION_WORK;

/// Malformed, mismatched or unrepresentable input. Lower failure and
/// valid-wide are [`TerminalVerdict`]s, never refusals. A failed
/// continuation or bridge inequality refuses its record: there is no truth
/// to judge it against.
///
/// Certificate families share this type so a composed check preserves the
/// specific refusal. Match the variants you handle and include a wildcard.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CertificateRefusal {
    #[error("candidate and supplier name different problems")]
    ProblemMismatch,
    #[error("candidate and supplier name different signed surfaces")]
    SurfaceMismatch,
    #[error("candidate time differs from the problem's terminal time")]
    TimeMismatch,
    #[error("candidate and supplier use different pressure representatives")]
    RepresentativeMismatch,
    #[error("candidate {component:?} word is NaN or infinite")]
    NonfiniteWord { component: Axis3 },
    #[error("candidate words differ from the bounded centre")]
    CentreMismatch,
    #[error("exact arithmetic exceeded its fixed width")]
    Capacity,
    #[error("absolute patch reference exceeds {ABSOLUTE_PATCH_SIGNED_MODES} nonzero signed modes")]
    AbsolutePatchWork,
    #[error("absolute patch half-diagonal tolerance is not positive")]
    NonPositivePatchWidth,
    #[error("operand exceeds the admitted {OPERAND_BITS}-bit numerator or denominator")]
    OperandWidth,
    #[error("rational has a zero denominator")]
    ZeroDenominator,
    #[error("decimal spelling is malformed")]
    MalformedDecimal,
    #[error("{component:?} interval has lower endpoint above upper")]
    ReversedInterval { component: Axis3 },
    #[error("radius or bound is negative")]
    NegativeRadius,
    #[error("tolerance is not positive")]
    NonPositiveTolerance,
    #[error("length on {axis:?} is not positive")]
    NonPositiveLength { axis: Axis3 },
    #[error("viscosity is not positive")]
    NonPositiveViscosity,
    #[error("terminal time is not positive")]
    NonPositiveTime,
    #[error("mode {mode} has the zero frequency vector")]
    ZeroFrequency { mode: usize },
    #[error("mode {mode} is not exactly solenoidal")]
    Divergence { mode: usize },
    #[error("substep width is not positive")]
    NonPositiveWidth,
    #[error("operand is negative")]
    NegativeOperand,
    #[error("Taylor order is outside 1..={CONTINUATION_TAYLOR_ORDER}")]
    TaylorOrder,
    #[error("Taylor order times the bit size of h alpha exceeds {CONTINUATION_TAYLOR_BITS}")]
    TaylorWidth,
    #[error("rate is below C D + (C (V + b))^2/(4 nu)")]
    RateBelowPolynomial,
    #[error("h alpha exceeds one")]
    ExponentOutOfRange,
    #[error("exponential upper is below the Taylor upper of e^(h alpha)")]
    ExponentialBelowTaylor,
    #[error("substep excursion exceeds its barrier")]
    BarrierExceeded,
    #[error("substep excursion exceeds its outgoing radius")]
    HandoffExceeded,
    #[error("partition does not have exactly one more time than its nonempty records")]
    PartitionLength,
    #[error("partition does not start at zero")]
    PartitionStart,
    #[error("partition does not end at the terminal time")]
    PartitionEnd,
    #[error("substep {substep} ends before the next partition time")]
    PartitionGap { substep: usize },
    #[error("substep {substep} ends after the next partition time")]
    PartitionOverlap { substep: usize },
    #[error("a substep was checked under another viscosity")]
    ViscosityMismatch,
    #[error("outgoing radius of substep {substep} differs from the next incoming radius")]
    HandoffMismatch { substep: usize },
    #[error("V + b of substep {substep} exceeds the ceiling")]
    CeilingExceeded { substep: usize },
    #[error("restart ball, step or heat integral bound is not positive")]
    NonPositiveRestart,
    #[error("K0 + delta G + J M^2 exceeds M")]
    SelfMapExceeded,
    #[error("2 M J is not below one")]
    ContractionFailed,
    #[error("J^2 nu e_lo is below 2 delta for the heat integral bound J")]
    HeatIntegral,
    #[error("analytic radius is not positive")]
    NonPositiveAnalyticRadius,
    #[error("Euler lower bound is outside (0, 27182818283/10000000000]")]
    EulerBound,
    #[error("c_nu e_lo rho is below nu for the Euler lower bound e_lo")]
    ObservationConstant,
    #[error("support order is outside 1..={SUPPORT_ORDER}")]
    SupportOrder,
    #[error("the mode frequencies are linearly dependent")]
    SingularSupport,
    #[error("multiplier is bound to another support lattice")]
    SupportMismatch,
    #[error("multiplier was checked at another analytic radius")]
    AnalyticRadiusMismatch,
    #[error("multiplier needs the real field class")]
    FieldClassMismatch,
    #[error("reference support order is zero")]
    ReferenceOrder,
    #[error("box holds no nonzero lattice point")]
    LatticeEmpty,
    #[error("enumeration exceeds {PRESSURE_WORK} pairs")]
    PressureWork,
    #[error("entries certify different quantities or references")]
    QuantityMismatch,
    #[error("words are certified only by a judged verdict")]
    QuantityKind,
    #[error("summary components differ in problem, framework, quantity, reference or cost")]
    SummaryMismatch,
    #[error("pi lower bound is not in (0, 333/106]")]
    PiBound,
    #[error("box half-width is outside 1..={PRESSURE_BOX}")]
    PressureBox,
    #[error("Taylor order is outside 1..={PRESSURE_TAYLOR_ORDER}")]
    PressureTaylorOrder,
    #[error("pair p = {p:?}, q = {q:?} exceeds the angular bound 4/5")]
    PairExceeded { p: [i64; 3], q: [i64; 3] },
    #[error("tail on {axis:?} exceeds 125/158")]
    TailExceeded { axis: Axis3 },
    #[error("the box complement may hold a lattice point below the gap")]
    LatticeGap,
    #[error("measured cost declares no machine")]
    UndeclaredMachine,
    #[error("entries are on different axes")]
    AxisMismatch,
    #[error("mode {mode:?} occurs more than once")]
    DuplicateMode { mode: [i32; 3] },
    #[error("mode {mode:?} is zero or has a negative first nonzero coordinate")]
    NonPositiveRepresentative { mode: [i32; 3] },
    #[error("mode {mode:?} exceeds the declared coordinate degree")]
    DegreeExceeded { mode: [i32; 3] },
    #[error("room tau - B - eta is not positive")]
    NonPositiveRoom,
    #[error("screen precision exceeds {SUPREMUM_PRECISION_BITS} bits")]
    ScreenPrecision,
    #[error("convection target is not in (0, 1]")]
    ConvectionTarget,
    #[error("buffer radius is not in (0, rho)")]
    RadiusBuffer,
    #[error("pi upper bound is below 355/113")]
    PiUpperBound,
    #[error("tail interval count is outside 1..={CONVECTION_TAIL_INTERVALS}")]
    ConvectionTailIntervals,
    #[error("convection box exceeds {CONVECTION_WORK} pairs")]
    ConvectionWork,
    #[error("pair p = {p:?}, q = {q:?} exceeds the convection target")]
    KernelPairExceeded { p: [i64; 3], q: [i64; 3] },
    #[error("tail interval {interval} exceeds the convection target")]
    KernelTailExceeded { interval: u32 },
    #[error("reference schema or time degree is not {REFERENCE_SCHEMA} cubic")]
    ReferenceSchema,
    #[error("reference mode order, cell count or row lengths are malformed")]
    ReferenceShape,
    #[error("reference names another problem, support, radius or cell partition")]
    ReferenceMismatch,
    #[error("reference node {node} of mode {mode} is not exactly solenoidal")]
    NotSolenoidal { node: usize, mode: usize },
    #[error("reference initial node differs from U")]
    InitialMismatch,
    #[error("reference rational exceeds the admitted {OPERAND_BITS}-bit width")]
    ReferenceWidth,
    #[error("computed {which:?} upper of cell {cell} exceeds the supplied bound")]
    ReferenceBoundExceeded { cell: usize, which: ReferenceBound },
    #[error("forcing upper exceeds the supplied G")]
    ForcingExceeded,
    #[error("interval has lower endpoint above upper")]
    InvertedInterval,
    #[error(
        "band {degree:?} has no native norming factor: 242 n_j^2 >= 49 M^2, which covers 2 n_j >= M"
    )]
    NativeBand { degree: [u32; 3] },
    #[error("a supplier assertion is not declared")]
    UndeclaredSupplier,
    #[error("mode {mode:?} is listed without its negative")]
    UnpairedMode { mode: [i32; 3] },
    #[error("the box of mode {mode:?} is not compatible with conjugate symmetry")]
    ConjugateMismatch { mode: [i32; 3] },
    #[error("Lean prefix is not an identifier [A-Za-z][A-Za-z0-9_]*")]
    LeanIdentifier,
    #[error("row cutoff is not positive")]
    NonPositiveCutoff,
    #[error("row enumeration exceeds {ROW_WORK} box terms")]
    RowWork,
    #[error("normal row cutoff does not exceed the reference wave number bound")]
    CutoffBelowReference,
    #[error("tangential row cutoff is below 1/rho")]
    CutoffBelowDecay,
    #[error("rows are not the X, Y and Z components in order")]
    RowComponent,
    #[error("the Lean energy replay covers only the fixture torus (2, 3, 5) and its lattice")]
    LeanFixture,
    #[error("energy cutoff is not in (0, {ENERGY_LEVEL_CAP}]")]
    EnergyCutoff,
    #[error(
        "a module point with |n|^2 = {norm} is not decided against the cutoff by the pinned pi"
    )]
    EnergyCutoffAmbiguous { norm: i64 },
    #[error("energy centre row {row} is refused: {defect:?}")]
    EnergyCentre {
        row: usize,
        defect: EnergyCentreDefect,
    },
    #[error("energy level is not positive")]
    EnergyLevel,
    #[error("the H_0 upper of the centre exceeds H*")]
    EnergyCentreNorm,
    #[error("the tail bound nu L_e^2 - H*/2 is not above the level")]
    EnergyTail,
    #[error("the {sector:?} witness does not have the sector's dimension")]
    EnergyWitnessShape { sector: ParitySector },
    #[error("row {row} of the {sector:?} witness residual is not diagonally dominant")]
    EnergyWitnessResidual { sector: ParitySector, row: usize },
    #[error("decay anchors are empty, or an anchor's boundary or cell range is off the reference")]
    DecayShape,
    #[error("decay rate a is not positive")]
    DecayRate,
    #[error("cell {cell} is not covered by exactly one decay anchor, in order")]
    DecayCoverage { cell: usize },
    #[error("the level of decay anchor {anchor} is below the rate a")]
    DecayLevel { anchor: usize },
    #[error("decay anchor {anchor}: level - H_0 transfer/2 is below the rate a on its cells")]
    DecayTransfer { anchor: usize },
    #[error("decay certificate names another reference or another rate")]
    DecayMismatch,
    #[error("Bernstein reference schema is not {BERNSTEIN_SCHEMA}")]
    BernsteinSchema,
    #[error("Bernstein cell count, control count or bound count is malformed")]
    BernsteinShape,
    #[error("physical support radius is outside 1..={PHYSICAL_SUPPORT_CAP}")]
    BernsteinSupportRadius,
    #[error("frequency {frequency:?} breaks the physical support: {defect:?}")]
    BernsteinSupport {
        frequency: [i64; 3],
        defect: PhysicalSupportDefect,
    },
    #[error("control {control} of cell {cell}, row {mode}, is not exactly solenoidal")]
    BernsteinSolenoidal {
        cell: usize,
        control: usize,
        mode: usize,
    },
    #[error("Bernstein control 0 differs from U")]
    BernsteinInitial,
    #[error("Bernstein width is not positive, or the horizon is not C h or is below T")]
    BernsteinHorizon,
    #[error("computed {which:?} upper of cell {cell} exceeds the supplied bound")]
    BernsteinBoundExceeded { cell: usize, which: BernsteinBound },
    #[error("value has no packed mantissa at the control scale: {defect:?}")]
    BernsteinPacking { defect: PackingDefect },
    #[error(
        "defect bound count is not the cell count, the cell is absent, or an output exceeds 2 N_v"
    )]
    BernsteinDefectShape,
    #[error("computed defect upper of cell {cell} exceeds the supplied eps")]
    BernsteinDefectExceeded { cell: usize },
    #[error("tube cell count is outside 1..={TUBE_CELL_CAP}, or a per-cell count is not K")]
    TubeShape,
    #[error("tube L2 rate a is not positive")]
    TubeDecay,
    #[error("handoff delta_z, alpha or R_z is not positive")]
    TubeTarget,
    #[error(
        "tube cutoffs violate N_v > 0, L_0 > 0, N > N_v, N - N_v >= L_0, or differ from the constants'"
    )]
    TubeCascade,
    #[error("the defect has no tail allowance at a cascade cutoff")]
    TubeDefectTail,
    #[error("supplied conversion constant {which:?} is below its computed upper")]
    TubeConversion { which: ConversionConstant },
    #[error("ball slope is below (e^(a b) - 1)/a")]
    TubeBall,
    #[error("lambda_c = nu L_0^2 - S_c L_0 - H_c is not positive on cell {cell}")]
    TubeRate { cell: usize },
    #[error("L_0 or N is below (S_c + R_c)/(2 nu) on cell {cell}")]
    TubeCutoff { cell: usize },
    #[error("a forcing rate equals a solved rate on cell {cell}")]
    TubeResonance { cell: usize },
    #[error("centre residual eps_z + gamma exceeds alpha delta_z")]
    TubeResidual,
    #[error("guard C(L_0) D + W < R_c fails on cell {cell}")]
    TubeGuard { cell: usize },
    #[error("handoff entry D(b) + j exceeds delta_z")]
    TubeEntry,
    #[error("recorded d_z is below Y(b) + j_tail")]
    TubeTail,
    #[error("Theorem G gate x_z + d_z + E_z + J (2 S_z R_z + R_z^2) < R_z fails")]
    TubeTrap,
    #[error("centre residual upper exceeds the supplied eps_z")]
    CentreResidual,
    #[error("centre analytic mass upper exceeds the supplied S_z")]
    CentreMass,
    #[error("centre distance upper ||U - z||_2 exceeds its supplied bound")]
    CentreDistance,
    #[error("coercivity certificate names another problem or centre")]
    CentreCoercivityMismatch,
    #[error("the centre residual has no tail bound at N: 2 N_z > N")]
    CentreTail,
    #[error("the endpoint mismatch has no tail bound at N: max(N_v, N_z) > N")]
    EndpointTail,
    #[error("bytes are not a Bernstein reference record: {defect:?}")]
    BernsteinCodec { defect: BernsteinCodecDefect },
}

#[cfg(test)]
mod tests;
