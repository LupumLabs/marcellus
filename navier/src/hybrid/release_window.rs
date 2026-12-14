//! Endpoint readings across a declared family of stationary release times.

use super::{
    AmountThreshold, CellObservationError, EpisodeOrigin, EpisodePacketStatus, ReferenceEpisode,
    State, ThresholdDecision,
};
use crate::{
    binary64::{Finite, Nonnegative},
    reference::{
        history::{
            AmountRadius, ElapsedTime, HistoryError,
            release_time::{at_or_after, maximum_displacement},
        },
        observation::classify,
    },
};

pub use crate::reference::history::release_time::{ReleaseTimeWindow, ReleaseTimeWindowError};

#[derive(Debug, thiserror::Error)]
pub enum ReleaseWindowObservationError {
    #[error(transparent)]
    Cell(CellObservationError),
    #[error("release-time observation requires a released packet")]
    NotReleased,
    #[error("release-time observation requires a stationary carrier")]
    Moving,
    #[error("the actual reference release lies outside the declared window")]
    ReleaseOutside,
    #[error("the reference observation precedes the end of the release-time window")]
    BeforeClosure,
    #[error("the captured release-time reference is invalid")]
    Origin,
    #[error("release-time bound arithmetic refused: {0:?}")]
    History(HistoryError),
}

/// One installed cut compared with every release time in the declared window.
///
/// The family shares the captured initial field, stock, stationary deposition
/// position and stored generator. Its time axis is exact elapsed seconds since
/// the episode origin. The caller supplies the event-time assumption; this
/// reading establishes neither autonomous firstness nor action permission.
///
/// ```compile_fail
/// use navier::hybrid::{AmountThreshold, ReferenceEpisode, ReleaseTimeWindow};
/// fn replace(episode: ReferenceEpisode, threshold: AmountThreshold,
///            window: ReleaseTimeWindow) {
///     let reading = episode.cell_amount_for_release_window(0, threshold, window).unwrap();
///     let historical = episode.close();
///     println!("{:?}", reading.decision());
///     drop(historical);
/// }
/// ```
pub struct ReleaseWindowReading<'a> {
    episode: &'a ReferenceEpisode,
    release_elapsed: &'a ElapsedTime,
    release_ordinal: u64,
    cell: usize,
    threshold: AmountThreshold,
    window: ReleaseTimeWindow,
    timing: AmountRadius,
    radius: AmountRadius,
    decision: ThresholdDecision,
}

impl ReleaseWindowReading<'_> {
    pub fn installed(&self) -> &State {
        self.episode.state()
    }

    pub fn origin(&self) -> &EpisodeOrigin {
        self.episode.origin()
    }

    /// The exact reference observation time, independent of the native clock.
    pub fn elapsed(&self) -> &ElapsedTime {
        self.episode.elapsed()
    }

    pub fn release_elapsed(&self) -> &ElapsedTime {
        self.release_elapsed
    }

    pub fn release_ordinal(&self) -> u64 {
        self.release_ordinal
    }

    pub fn ordinal(&self) -> u64 {
        self.episode.ordinal()
    }

    pub fn window(&self) -> ReleaseTimeWindow {
        self.window
    }

    pub fn nominal_radius(&self) -> &AmountRadius {
        self.episode.radius()
    }

    pub fn timing_radius(&self) -> &AmountRadius {
        &self.timing
    }

    pub fn radius(&self) -> &AmountRadius {
        &self.radius
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    pub fn center_bits(&self) -> u64 {
        self.episode.state().dissolved()[self.cell].to_bits()
    }

    pub fn threshold(&self) -> AmountThreshold {
        self.threshold
    }

    pub fn decision(&self) -> ThresholdDecision {
        self.decision
    }
}

impl ReferenceEpisode {
    /// Reads a fixed post-release endpoint against the declared time family.
    ///
    /// The observation must follow the entire window, including its upper
    /// endpoint's reset. Admission and arithmetic allocate nothing, debit no
    /// allowance and leave the live episode unchanged on every outcome.
    pub fn cell_amount_for_release_window(
        &self,
        cell: usize,
        threshold: AmountThreshold,
        window: ReleaseTimeWindow,
    ) -> Result<ReleaseWindowReading<'_>, ReleaseWindowObservationError> {
        let center = match self.state().dissolved().get(cell) {
            Some(value) => {
                Finite::from_bits(value.to_bits()).ok_or(ReleaseWindowObservationError::Origin)?
            }
            None => {
                return Err(ReleaseWindowObservationError::Cell(
                    CellObservationError::Cell {
                        cell,
                        cells: self.origin().cells(),
                    },
                ));
            }
        };
        let (release_elapsed, release_ordinal) = match self.packet_status() {
            EpisodePacketStatus::Released { elapsed, ordinal } => (elapsed, *ordinal),
            EpisodePacketStatus::Present(_) | EpisodePacketStatus::InitiallyAbsent => {
                return Err(ReleaseWindowObservationError::NotReleased);
            }
        };
        let velocity = Finite::from_bits(self.origin().velocity_bits())
            .ok_or(ReleaseWindowObservationError::Origin)?;
        if velocity.magnitude().parts().0 != 0 {
            return Err(ReleaseWindowObservationError::Moving);
        }
        let (lower, upper) = window
            .bounds()
            .map_err(ReleaseWindowObservationError::History)?;
        let displacement = maximum_displacement(&lower, release_elapsed, &upper)
            .ok_or(ReleaseWindowObservationError::ReleaseOutside)?;
        if !at_or_after(self.elapsed(), &upper) {
            return Err(ReleaseWindowObservationError::BeforeClosure);
        }
        let stock = match self.origin().packet_bits() {
            Some((_, stock)) => {
                Nonnegative::from_bits(stock).map_err(|_| ReleaseWindowObservationError::Origin)?
            }
            None => return Err(ReleaseWindowObservationError::Origin),
        };
        let rates = self.origin().rate_bits();
        let right =
            Nonnegative::from_bits(rates[0]).map_err(|_| ReleaseWindowObservationError::Origin)?;
        let left =
            Nonnegative::from_bits(rates[1]).map_err(|_| ReleaseWindowObservationError::Origin)?;
        let timing = AmountRadius::release_timing(stock, [right, left], &displacement)
            .map_err(ReleaseWindowObservationError::History)?;
        let radius = self
            .radius()
            .after_delay(timing.numerator())
            .map_err(ReleaseWindowObservationError::History)?;
        let decision = classify(center, radius.numerator(), threshold);
        Ok(ReleaseWindowReading {
            episode: self,
            release_elapsed,
            release_ordinal,
            cell,
            threshold,
            window,
            timing,
            radius,
            decision,
        })
    }
}
