//! A finite sharp amount controller with one retained pending transaction.

use super::{
    AmountThreshold, EpisodeCellReading, EpisodeDelay, EpisodeError, EpisodeRelease,
    EpisodeSnapshot, Horizon, ReferenceEpisode, State, ThresholdDecision,
};
use crate::reference::{
    duration::Duration,
    history::{ElapsedTime, HistoryError},
    release::audit::AuditBudget as ReleaseBudget,
    rhs::AuditBudget as RhsBudget,
    transport::periodic::audit::{EndpointBudget, EndpointLimit},
};

mod phase;
use phase::{Event, MAX_SAMPLES, Phase, Progress, transition};

/// A scheduled observation cut and its existing endpoint assessment limit.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AmountSample {
    pub horizon: Horizon,
    pub limit: EndpointLimit,
}

#[derive(Debug, thiserror::Error)]
pub enum ControllerAdmissionError {
    #[error("amount controller requires 1..=64 samples, received {actual}")]
    Length { actual: usize },
    #[error("observation cell {cell} is outside {cells} cells")]
    Cell { cell: usize, cells: usize },
    #[error("sample {sample} does not reach its exact scheduled reference time")]
    Time { sample: usize },
    #[error("installed clock does not match the episode's exact reference time")]
    Clock,
    #[error("controller time arithmetic refused: {0:?}")]
    History(HistoryError),
}

/// Admission returns the same episode without numerical work or installation.
pub struct ControllerAdmissionRefusal {
    episode: ReferenceEpisode,
    error: ControllerAdmissionError,
}

impl ControllerAdmissionRefusal {
    pub fn error(&self) -> &ControllerAdmissionError {
        &self.error
    }

    pub fn episode(&self) -> &ReferenceEpisode {
        &self.episode
    }

    pub fn into_parts(self) -> (ReferenceEpisode, ControllerAdmissionError) {
        (self.episode, self.error)
    }
}

impl std::fmt::Debug for ControllerAdmissionRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ControllerAdmissionRefusal")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Display for ControllerAdmissionRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.error, formatter)
    }
}

impl std::error::Error for ControllerAdmissionRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

#[derive(Debug, thiserror::Error)]
pub enum ControllerError {
    #[error("scheduled flow refused: {0}")]
    Delay(EpisodeError),
    #[error("established release refused: {0}")]
    Release(EpisodeError),
}

/// Historical receipts grant no continuing authority. A retained delay is
/// returned on action retry success even though that invocation did not flow.
#[allow(clippy::large_enum_variant)] // Bounded records remain inline.
pub enum ControllerStep {
    SampleComplete {
        sample: usize,
        decision: ThresholdDecision,
        delay: Option<EpisodeDelay>,
        release: Option<EpisodeRelease>,
    },
    Unresolved {
        sample: usize,
        delay: Option<EpisodeDelay>,
    },
    Completed,
}

/// Owns a finite schedule, its continuing episode and one pending sharp guard.
///
/// Each true sample requests the existing one-shot stock release. Unavailable
/// release remains pending; neither it nor unresolved evidence advances the
/// schedule. There is no refinement, physical hold or mutable episode escape.
///
/// ```compile_fail
/// use navier::hybrid::AmountController;
/// fn bypass(controller: &mut AmountController) {
///     controller.state().dissolved()[0] = 10.0;
/// }
/// ```
pub struct AmountController {
    episode: ReferenceEpisode,
    samples: [Option<AmountSample>; MAX_SAMPLES],
    cell: usize,
    threshold: AmountThreshold,
    progress: Progress,
    pending_delay: Option<EpisodeDelay>,
}

fn time_word(bits: u64) -> Result<ElapsedTime, ControllerAdmissionError> {
    let duration = Duration::from_bits(bits).map_err(|_| ControllerAdmissionError::Clock)?;
    ElapsedTime::ZERO
        .after_delay(duration)
        .map_err(ControllerAdmissionError::History)
}

fn admit_schedule(
    episode: &ReferenceEpisode,
    cell: usize,
    samples: &[AmountSample],
) -> Result<Progress, ControllerAdmissionError> {
    let progress = Progress::new(samples.len()).map_err(|_| ControllerAdmissionError::Length {
        actual: samples.len(),
    })?;
    let cells = episode.origin().cells();
    if cell >= cells {
        return Err(ControllerAdmissionError::Cell { cell, cells });
    }
    let mut reached = time_word(episode.origin().time_bits())?.numerator().clone();
    if reached.overflowing_add(episode.elapsed().numerator())
        || reached != *time_word(episode.state().time().to_bits())?.numerator()
    {
        return Err(ControllerAdmissionError::Clock);
    }
    let mut source = episode.state().time();
    for (sample, entry) in samples.iter().enumerate() {
        let target = entry.horizon.value();
        let duration = target - source;
        if (sample == 0 && target < source)
            || (sample != 0 && target <= source)
            || !duration.is_finite()
            || duration < 0.0
        {
            return Err(ControllerAdmissionError::Time { sample });
        }
        let duration =
            time_word(duration.to_bits()).map_err(|_| ControllerAdmissionError::Time { sample })?;
        let target =
            time_word(target.to_bits()).map_err(|_| ControllerAdmissionError::Time { sample })?;
        if reached.overflowing_add(duration.numerator()) || reached != *target.numerator() {
            return Err(ControllerAdmissionError::Time { sample });
        }
        source = entry.horizon.value();
    }
    Ok(progress)
}

impl ReferenceEpisode {
    /// Consumes the actual episode into an immutable admitted schedule.
    /// The first sample may observe its current cut without a delay.
    #[allow(clippy::result_large_err)] // Restore the actual episode on admission refusal.
    pub fn into_amount_controller(
        self,
        cell: usize,
        threshold: AmountThreshold,
        samples: &[AmountSample],
    ) -> Result<AmountController, ControllerAdmissionRefusal> {
        let progress = match admit_schedule(&self, cell, samples) {
            Ok(progress) => progress,
            Err(error) => {
                return Err(ControllerAdmissionRefusal {
                    episode: self,
                    error,
                });
            }
        };
        let mut stored = [None; MAX_SAMPLES];
        for (index, sample) in samples.iter().enumerate() {
            stored[index] = Some(*sample);
        }
        Ok(AmountController {
            episode: self,
            samples: stored,
            cell,
            threshold,
            progress,
            pending_delay: None,
        })
    }
}

impl AmountController {
    pub fn state(&self) -> &State {
        self.episode.state()
    }

    pub fn snapshot(&self) -> EpisodeSnapshot {
        self.episode.snapshot()
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    pub fn threshold(&self) -> AmountThreshold {
        self.threshold
    }

    pub fn sample(&self, index: usize) -> Option<AmountSample> {
        self.samples.get(index).copied().flatten()
    }

    pub fn sample_index(&self) -> usize {
        self.progress.index()
    }

    pub fn remaining_samples(&self) -> usize {
        self.progress.samples() - self.progress.index()
    }

    pub fn is_complete(&self) -> bool {
        matches!(self.progress.phase(), Phase::Completed)
    }

    pub fn pending_decision(&self) -> Option<ThresholdDecision> {
        match self.progress.phase() {
            Phase::PendingDecision(decision) => Some(decision),
            Phase::NeedRelease => Some(ThresholdDecision::AtOrAbove),
            Phase::NeedFlow | Phase::Completed => None,
        }
    }

    /// Borrows the actual pending pre-action cut and its cumulative enclosure.
    /// Completion returns no pending reading, even if field words repeat.
    pub fn pending_reading(&self) -> Option<EpisodeCellReading<'_>> {
        self.pending_decision().map(|_| {
            self.episode
                .cell_amount(self.cell, self.threshold)
                .expect("admitted pending observation cell")
        })
    }

    pub fn close(self) -> EpisodeSnapshot {
        self.episode.close()
    }

    /// Reaches at most one sample. Ordinary refusal retains this owner and
    /// every reached debit. Unresolved resumption does no flow or audit work.
    pub fn resume(
        &mut self,
        rhs: &mut RhsBudget,
        endpoint: &mut EndpointBudget,
        release: &mut ReleaseBudget,
    ) -> Result<ControllerStep, ControllerError> {
        let sample = self.progress.index();
        if matches!(self.progress.phase(), Phase::Completed) {
            return Ok(ControllerStep::Completed);
        }
        if matches!(self.progress.phase(), Phase::NeedFlow) {
            let entry = self.samples[sample].expect("admitted live sample");
            // Precheck the marker before any physical work. Only the decision
            // payload changes after installation, with the same valid progress.
            transition(
                self.progress,
                Event::ObservationReady(ThresholdDecision::Unresolved),
            )
            .expect("admitted flow phase");
            if entry.horizon.value() != self.state().time() {
                self.pending_delay = Some(
                    self.episode
                        .advance_until_audited(entry.horizon.value(), entry.limit, rhs, endpoint)
                        .map_err(ControllerError::Delay)?,
                );
            }
            let decision = self
                .episode
                .cell_amount(self.cell, self.threshold)
                .expect("admitted observation cell")
                .decision();
            self.progress = transition(self.progress, Event::ObservationReady(decision))
                .expect("prechecked observation phase");
        }
        if let Phase::PendingDecision(decision) = self.progress.phase() {
            self.progress =
                transition(self.progress, Event::Decide).expect("admitted decision phase");
            match decision {
                ThresholdDecision::Unresolved => {
                    return Ok(ControllerStep::Unresolved {
                        sample,
                        delay: self.pending_delay.take(),
                    });
                }
                ThresholdDecision::Below => {
                    return Ok(ControllerStep::SampleComplete {
                        sample,
                        decision,
                        delay: self.pending_delay.take(),
                        release: None,
                    });
                }
                ThresholdDecision::AtOrAbove => {}
            }
        }
        let completed =
            transition(self.progress, Event::ReleaseInstalled).expect("admitted release phase");
        let receipt = self
            .episode
            .release_audited(release)
            .map_err(ControllerError::Release)?;
        // No fallible operation separates commit from successor publication.
        self.progress = completed;
        Ok(ControllerStep::SampleComplete {
            sample,
            decision: ThresholdDecision::AtOrAbove,
            delay: self.pending_delay.take(),
            release: Some(receipt),
        })
    }
}
