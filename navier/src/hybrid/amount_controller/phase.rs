//! The persistent transaction marker used by the finite amount controller.

use crate::reference::observation::ThresholdDecision;

pub(super) const MAX_SAMPLES: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Phase {
    NeedFlow,
    PendingDecision(ThresholdDecision),
    NeedRelease,
    Completed,
}

/// This is the controller's sole phase and index record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Progress {
    index: usize,
    samples: usize,
    phase: Phase,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Event {
    ObservationReady(ThresholdDecision),
    Decide,
    ReleaseInstalled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TransitionError {
    InvalidProgress,
    WrongPhase,
}

impl Progress {
    pub(super) fn new(samples: usize) -> Result<Self, TransitionError> {
        if samples == 0 || samples > MAX_SAMPLES {
            return Err(TransitionError::InvalidProgress);
        }
        Ok(Self {
            index: 0,
            samples,
            phase: Phase::NeedFlow,
        })
    }

    pub(super) fn index(self) -> usize {
        self.index
    }

    pub(super) fn samples(self) -> usize {
        self.samples
    }

    pub(super) fn phase(self) -> Phase {
        self.phase
    }
}

fn valid(progress: Progress) -> bool {
    if progress.samples == 0 || progress.samples > MAX_SAMPLES || progress.index > progress.samples
    {
        return false;
    }
    match progress.phase {
        Phase::Completed => progress.index == progress.samples,
        _ => progress.index < progress.samples,
    }
}

/// Called only after `valid` has established a live sample with index below 64.
fn complete(progress: Progress) -> Progress {
    let index = progress.index + 1;
    Progress {
        index,
        samples: progress.samples,
        phase: if index == progress.samples {
            Phase::Completed
        } else {
            Phase::NeedFlow
        },
    }
}

/// Precompute a marker, then publish it only after its corresponding event.
/// A refused physical operation keeps the original marker and all reached work.
pub(super) fn transition(progress: Progress, event: Event) -> Result<Progress, TransitionError> {
    if !valid(progress) {
        return Err(TransitionError::InvalidProgress);
    }
    match (progress.phase, event) {
        (Phase::NeedFlow, Event::ObservationReady(decision)) => Ok(Progress {
            phase: Phase::PendingDecision(decision),
            ..progress
        }),
        (Phase::PendingDecision(ThresholdDecision::Below), Event::Decide)
        | (Phase::NeedRelease, Event::ReleaseInstalled) => Ok(complete(progress)),
        (Phase::PendingDecision(ThresholdDecision::AtOrAbove), Event::Decide) => Ok(Progress {
            phase: Phase::NeedRelease,
            ..progress
        }),
        (Phase::PendingDecision(ThresholdDecision::Unresolved), Event::Decide) => Ok(progress),
        _ => Err(TransitionError::WrongPhase),
    }
}
