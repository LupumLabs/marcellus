use helena::{ChannelLayout, FrameSpan, Samples};

use super::{ControlObservationSpec, ObservationWindow};
use crate::acceptance::WaveformDescriptor;
use crate::control::{ControlRuntimeLimits, ControlTrajectory, LatentControlSurface};
use crate::vae::VaeCodec;

/// Whether a signed descriptor vector contains an exact observed difference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorChange {
    /// At least one descriptor coordinate changed; this does not establish causality.
    DifferenceObserved,
    /// No descriptor change was observed. Acoustic responsiveness remains unresolved.
    ExactlyUnchanged,
}

/// A descriptor extracted from one complete, explicitly positioned PCM window.
#[derive(Debug)]
pub struct WindowObservation {
    window: ObservationWindow,
    values: Box<[f64]>,
}

impl WindowObservation {
    pub(super) fn new(window: ObservationWindow, values: Box<[f64]>) -> Self {
        Self { window, values }
    }

    /// Complete source interval used for the descriptor.
    pub const fn window(&self) -> ObservationWindow {
        self.window
    }

    /// Finite descriptor values in the caller-declared order.
    pub fn values(&self) -> &[f64] {
        &self.values
    }
}

/// Signed descriptor change relative to the same run's preceding baseline.
#[derive(Debug)]
pub struct SignedDescriptorResponse {
    window_index: usize,
    delta: Box<[f64]>,
    change: DescriptorChange,
}

impl SignedDescriptorResponse {
    pub(super) fn new(window_index: usize, delta: Box<[f64]>, change: DescriptorChange) -> Self {
        Self {
            window_index,
            delta,
            change,
        }
    }

    /// Response's index in this report's observation array; baseline is zero.
    pub const fn window_index(&self) -> usize {
        self.window_index
    }

    /// `response - baseline`, with finite signed values and no norm reduction.
    pub fn delta(&self) -> &[f64] {
        &self.delta
    }

    /// Exact observed difference, without acoustic pass/fail thresholds.
    pub const fn change(&self) -> DescriptorChange {
        self.change
    }
}

pub(super) struct ObservationSources<'a, D: WaveformDescriptor + ?Sized> {
    pub codec: &'a VaeCodec,
    pub surface: &'a LatentControlSurface,
    pub trajectory: &'a ControlTrajectory,
    pub spec: &'a ControlObservationSpec,
    pub descriptor: &'a D,
    pub runtime_limits: ControlRuntimeLimits,
}

/// Completed observations associated with the actual borrowed run inputs.
///
/// These live references identify the source used in this process. They are not
/// durable fingerprints, serialization capabilities, or acoustic certification.
/// A descriptor instance's internal state is not snapshotted by its reference.
/// The report contains complete decoded evidence; it makes no delivery claim.
pub struct ControlObservationReport<'a, D: WaveformDescriptor + ?Sized> {
    source: ObservationSources<'a, D>,
    decoded_samples: Samples,
    observations: Box<[WindowObservation]>,
    responses: Box<[SignedDescriptorResponse]>,
}

impl<'a, D: WaveformDescriptor + ?Sized> ControlObservationReport<'a, D> {
    pub(super) fn new(
        source: ObservationSources<'a, D>,
        decoded_samples: Samples,
        observations: Box<[WindowObservation]>,
        responses: Box<[SignedDescriptorResponse]>,
    ) -> Self {
        Self {
            source,
            decoded_samples,
            observations,
            responses,
        }
    }

    /// The actual codec used for this continuing run.
    pub fn codec(&self) -> &'a VaeCodec {
        self.source.codec
    }

    /// The actual projection surface.
    pub fn surface(&self) -> &'a LatentControlSurface {
        self.source.surface
    }

    /// The actual scheduled controls.
    pub fn trajectory(&self) -> &'a ControlTrajectory {
        self.source.trajectory
    }

    /// The actual polymorphic descriptor instance; its semantics are caller-owned.
    pub fn descriptor(&self) -> &'a D {
        self.source.descriptor
    }

    /// Complete window metadata, width, and explicit measurement policy.
    pub fn spec(&self) -> &'a ControlObservationSpec {
        self.source.spec
    }

    /// The exact decoder admission policy used to open this run.
    pub const fn runtime_limits(&self) -> ControlRuntimeLimits {
        self.source.runtime_limits
    }

    /// Complete accepted input extent, independent of PCM buffering.
    pub fn input_span(&self) -> FrameSpan {
        self.source.trajectory.span()
    }

    /// Actual decoded channel layout.
    pub fn layout(&self) -> ChannelLayout {
        self.source.codec.layout()
    }

    /// Samples per channel decoded through the successful finish tail.
    pub const fn decoded_samples(&self) -> Samples {
        self.decoded_samples
    }

    /// Complete baseline followed by ordered response observations.
    pub fn observations(&self) -> &[WindowObservation] {
        &self.observations
    }

    /// Preceding baseline used for every response vector.
    pub fn baseline(&self) -> &WindowObservation {
        &self.observations[0]
    }

    /// Signed changes for response windows, in the same declared order.
    pub fn responses(&self) -> &[SignedDescriptorResponse] {
        &self.responses
    }
}
