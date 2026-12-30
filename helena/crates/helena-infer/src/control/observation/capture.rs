use helena::{ChannelLayout, Pcm, Samples};

use super::{
    ControlObservationError, ControlObservationResource, ControlObservationSpec,
    ControlObservationStage, DescriptorChange, SignedDescriptorResponse, WindowObservation,
};
use crate::acceptance::WaveformDescriptor;

pub(super) struct WindowCapture<'a> {
    spec: &'a ControlObservationSpec,
    layout: ChannelLayout,
    horizon: Samples,
    position: u64,
    buffer: Vec<f32>,
    observations: Vec<WindowObservation>,
}

impl<'a> WindowCapture<'a> {
    pub(super) fn new(
        spec: &'a ControlObservationSpec,
        layout: ChannelLayout,
        horizon: Samples,
    ) -> Self {
        Self {
            spec,
            layout,
            horizon,
            position: 0,
            buffer: Vec::new(),
            observations: Vec::with_capacity(spec.windows().len()),
        }
    }

    pub(super) fn feed<D: WaveformDescriptor + ?Sized>(
        &mut self,
        pcm: &Pcm,
        descriptor: &D,
    ) -> Result<(), ControlObservationError> {
        if pcm.rate() != self.spec.source_clock().sample_rate() {
            return Err(ControlObservationError::PcmRate {
                expected: self.spec.source_clock().sample_rate(),
                actual: pcm.rate(),
            });
        }
        if pcm.layout() != self.layout {
            return Err(ControlObservationError::PcmLayout {
                expected: self.layout,
                actual: pcm.layout(),
            });
        }
        let end = self.position.checked_add(pcm.len_samples().get()).ok_or(
            ControlObservationError::ResourceOverflow {
                resource: ControlObservationResource::DecodedSamples,
            },
        )?;
        if end > self.horizon.get() {
            return Err(ControlObservationError::PcmExtent {
                expected: self.horizon,
                actual: Samples(end),
            });
        }
        while let Some(&window) = self.spec.windows().get(self.observations.len()) {
            let start = window.start().get().max(self.position);
            let stop = window.end().get().min(end);
            if start >= stop {
                break;
            }
            if self.buffer.is_empty() {
                let capacity = scalar_count(window.frames().get(), self.layout)?;
                super::spec::require_limit(
                    ControlObservationResource::WindowPcmScalars,
                    capacity,
                    self.spec.limits().max_window_pcm_scalars(),
                )?;
                self.buffer = Vec::with_capacity(capacity);
            }
            let first = scalar_count(start - self.position, self.layout)?;
            let last = scalar_count(stop - self.position, self.layout)?;
            self.buffer.extend_from_slice(&pcm.samples()[first..last]);
            if stop < window.end().get() {
                break;
            }
            let index = self.observations.len();
            let pcm = Pcm::new(window.rate(), self.layout, std::mem::take(&mut self.buffer))
                .map_err(|cause| ControlObservationError::Execution {
                    stage: ControlObservationStage::Capture,
                    cause,
                })?;
            if pcm.len_samples() != window.frames() {
                return Err(ControlObservationError::WindowCoverage {
                    index,
                    expected: window.frames(),
                    actual: pcm.len_samples(),
                });
            }
            let frame = descriptor
                .describe(&pcm)
                .map_err(|cause| ControlObservationError::DescriptorFailure { index, cause })?;
            let expected = self.spec.descriptor_dim().get();
            if frame.len() != expected {
                return Err(ControlObservationError::DescriptorWidth {
                    index,
                    expected,
                    actual: frame.len(),
                });
            }
            // Copy only the admitted width; do not retain callback vector reserves.
            self.observations
                .push(WindowObservation::new(window, frame.values().into()));
        }
        self.position = end;
        Ok(())
    }

    pub(super) fn finish(self) -> Result<Box<[WindowObservation]>, ControlObservationError> {
        if self.position != self.horizon.get() {
            return Err(ControlObservationError::PcmExtent {
                expected: self.horizon,
                actual: Samples(self.position),
            });
        }
        let expected = self.spec.windows().len();
        if self.observations.len() != expected {
            return Err(ControlObservationError::IncompleteWindows {
                expected,
                actual: self.observations.len(),
            });
        }
        Ok(self.observations.into_boxed_slice())
    }
}

fn scalar_count(frames: u64, layout: ChannelLayout) -> Result<usize, ControlObservationError> {
    usize::try_from(frames)
        .ok()
        .and_then(|frames| frames.checked_mul(layout.channels()))
        .ok_or(ControlObservationError::ResourceOverflow {
            resource: ControlObservationResource::WindowPcmScalars,
        })
}

pub(super) fn signed_responses(
    observations: &[WindowObservation],
) -> Result<Box<[SignedDescriptorResponse]>, ControlObservationError> {
    let Some(baseline) = observations.first() else {
        return Err(ControlObservationError::IncompleteWindows {
            expected: 2,
            actual: 0,
        });
    };
    let mut responses = Vec::with_capacity(observations.len() - 1);
    for (index, observation) in observations.iter().enumerate().skip(1) {
        let mut delta = Vec::with_capacity(baseline.values().len());
        for (coordinate, (&after, &before)) in observation
            .values()
            .iter()
            .zip(baseline.values())
            .enumerate()
        {
            let value = after - before;
            if !value.is_finite() {
                return Err(ControlObservationError::ResponseArithmetic { index, coordinate });
            }
            delta.push(value);
        }
        let change = if delta.iter().all(|value| *value == 0.0) {
            DescriptorChange::ExactlyUnchanged
        } else {
            DescriptorChange::DifferenceObserved
        };
        responses.push(SignedDescriptorResponse::new(
            index,
            delta.into_boxed_slice(),
            change,
        ));
    }
    Ok(responses.into_boxed_slice())
}
