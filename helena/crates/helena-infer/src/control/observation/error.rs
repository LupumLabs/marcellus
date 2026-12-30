use helena::{ChannelLayout, FramePosition, FrameSpan, SampleRate, Samples, TimeBase};

use super::{ObservationWindow, PcmPosition};
use crate::control::{ControlPushRefusal, ControlRuntimeError};

/// A counted resource at observation admission or capture.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlObservationResource {
    /// Baseline-plus-response window count.
    Windows,
    /// Interleaved scalars in the current PCM window.
    WindowPcmScalars,
    /// Retained descriptor and signed-delta scalars.
    DescriptorScalars,
    /// Complete decoded extent, in samples per channel.
    DecodedSamples,
}

impl std::fmt::Display for ControlObservationResource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Windows => "observation windows",
            Self::WindowPcmScalars => "window PCM scalars",
            Self::DescriptorScalars => "retained descriptor scalars",
            Self::DecodedSamples => "decoded samples",
        })
    }
}

/// Effectful stage at which a run was retired.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlObservationStage {
    /// Continuing decoder input execution.
    Push,
    /// Final decoder tail drain.
    Finish,
    /// PCM window construction.
    Capture,
}

impl std::fmt::Display for ControlObservationStage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Typed observation admission, execution, or evidence-arithmetic diagnostic.
#[derive(Debug, thiserror::Error)]
pub enum ControlObservationError {
    /// An observation interval must be nonempty.
    #[error("an observation window must be nonempty")]
    EmptyWindow,
    /// Its exclusive PCM endpoint is unrepresentable.
    #[error("observation window at {start:?} with {frames} overflows")]
    WindowEndpointOverflow {
        /// Requested origin.
        start: PcmPosition,
        /// Requested samples per channel.
        frames: Samples,
    },
    /// A baseline needs at least one later comparison window.
    #[error("observation needs at least one response window")]
    MissingResponseWindows,
    /// Caller-selected minimum duration must be positive.
    #[error("minimum observation window duration must be positive")]
    InvalidMinimumDuration,
    /// A ceiling is invalid or cannot fit host allocation arithmetic.
    #[error("invalid {resource} limit")]
    InvalidLimit {
        /// Invalid ceiling.
        resource: ControlObservationResource,
    },
    /// A checked resource count overflowed.
    #[error("{resource} count overflows")]
    ResourceOverflow {
        /// Overflowing count.
        resource: ControlObservationResource,
    },
    /// A requested payload exceeds its explicit ceiling.
    #[error("{resource} count {actual} exceeds limit {maximum}")]
    ResourceLimit {
        /// Counted payload.
        resource: ControlObservationResource,
        /// Requested count.
        actual: usize,
        /// Caller-selected ceiling.
        maximum: usize,
    },
    /// A window carries another waveform rate.
    #[error("observation window {index} has rate {actual}, expected {expected}")]
    WindowRate {
        /// Window index, with baseline at zero.
        index: usize,
        /// Source rate.
        expected: SampleRate,
        /// Requested rate.
        actual: SampleRate,
    },
    /// Ordered windows overlap or move backward.
    #[error("observation window {index} starts at {actual_start:?}, before {previous_end:?}")]
    WindowOrder {
        /// Window index.
        index: usize,
        /// Previous exclusive endpoint.
        previous_end: PcmPosition,
        /// Current origin.
        actual_start: PcmPosition,
    },
    /// Complete requested duration is below the caller's declared minimum.
    #[error("observation window {index} has {frames}, needs at least {minimum}")]
    InsufficientDuration {
        /// Window index.
        index: usize,
        /// Requested samples per channel.
        frames: Samples,
        /// Caller-selected minimum.
        minimum: Samples,
    },
    /// The actual source does not have the exact declared latent clock.
    #[error("observation source clock {actual} differs from {expected}")]
    ClockMismatch {
        /// Declared source clock.
        expected: TimeBase,
        /// Actual model or trajectory clock.
        actual: TimeBase,
    },
    /// The first consumer measures a fresh zero-origin performance.
    #[error("observation requires origin zero, received {actual:?}")]
    Origin {
        /// Actual trajectory origin.
        actual: FramePosition,
    },
    /// A requested complete window exceeds the decoded performance's extent.
    #[error("observation window {index} {window:?} exceeds horizon {horizon}")]
    OutsideHorizon {
        /// Window index.
        index: usize,
        /// Complete requested interval.
        window: ObservationWindow,
        /// Samples per channel available after finish.
        horizon: Samples,
    },
    /// Concrete control-runtime admission rejected the composition.
    #[error("control observation runtime admission: {0}")]
    RuntimeAdmission(#[source] ControlRuntimeError),
    /// Decoder preflight refused while the consuming harness was running.
    #[error("control observation push at {position:?} refused: {reason}")]
    RuntimeRefused {
        /// Unconsumed latent origin.
        position: FramePosition,
        /// Concrete runtime refusal.
        #[source]
        reason: ControlPushRefusal,
    },
    /// An effect failed; no continuing owner or partial report survives.
    #[error("control observation {stage} failed: {cause}")]
    Execution {
        /// Effectful stage.
        stage: ControlObservationStage,
        /// Underlying execution error.
        #[source]
        cause: helena::Error,
    },
    /// The actual returned input receipt broke source-contiguous progression.
    #[error(
        "input receipt {consumed:?} differs from next origin {expected_start:?} / returned position {next_position:?}"
    )]
    InputReceipt {
        /// Previous accepted endpoint.
        expected_start: FramePosition,
        /// Actual consumed input.
        consumed: FrameSpan,
        /// Returned owner's next input position.
        next_position: FramePosition,
    },
    /// PCM rate changed during the run.
    #[error("observation PCM rate {actual} differs from {expected}")]
    PcmRate {
        /// Source rate.
        expected: SampleRate,
        /// Actual block rate.
        actual: SampleRate,
    },
    /// PCM layout changed during the run.
    #[error("observation PCM layout {actual} differs from {expected}")]
    PcmLayout {
        /// Source layout.
        expected: ChannelLayout,
        /// Actual block layout.
        actual: ChannelLayout,
    },
    /// Complete PCM coverage differs from the source's exact sample extent.
    #[error("observation decoded {actual}, expected {expected}")]
    PcmExtent {
        /// Expected complete decoded extent.
        expected: Samples,
        /// Actual PCM endpoint.
        actual: Samples,
    },
    /// The collector did not finish all admitted windows.
    #[error("observation collected {actual} windows, expected {expected}")]
    IncompleteWindows {
        /// Admitted window count.
        expected: usize,
        /// Complete collected window count.
        actual: usize,
    },
    /// Captured samples differ from the complete interval claimed for a window.
    #[error("observation window {index} contains {actual}, expected {expected}")]
    WindowCoverage {
        /// Complete window index.
        index: usize,
        /// Requested duration.
        expected: Samples,
        /// Captured duration.
        actual: Samples,
    },
    /// The polymorphic descriptor rejected a complete PCM window.
    #[error("descriptor for observation window {index} failed: {cause}")]
    DescriptorFailure {
        /// Complete window index.
        index: usize,
        /// Descriptor error.
        #[source]
        cause: helena::Error,
    },
    /// Descriptor output differs from its caller-declared width.
    #[error("descriptor for observation window {index} has width {actual}, expected {expected}")]
    DescriptorWidth {
        /// Complete window index.
        index: usize,
        /// Declared width.
        expected: usize,
        /// Returned width.
        actual: usize,
    },
    /// Two finite descriptor values produced an unrepresentable signed delta.
    #[error("signed response for window {index}, coordinate {coordinate} is not finite")]
    ResponseArithmetic {
        /// Response window index.
        index: usize,
        /// Descriptor coordinate.
        coordinate: usize,
    },
}
