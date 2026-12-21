use std::fmt;

use crate::KnowledgeTime;

use super::{FxRate, FxRateCoordinate, FxRatePayload, FxRateRevision, FxRateSelection, FxRates};

pub(super) fn select<'rates>(
    registry: &'rates FxRates,
    coordinate: &FxRateCoordinate,
    as_of: KnowledgeTime,
) -> Result<SelectedFxRate<'rates>, FxRateError> {
    let stream = registry
        .stream_for(coordinate)
        .ok_or_else(|| FxRateError::MissingCoordinate {
            coordinate: coordinate.clone(),
        })?;
    let FxRateSelection::Available(selected) = stream.latest_known_at(as_of) else {
        return Err(FxRateError::UnavailableAtCutoff { as_of });
    };
    let FxRatePayload::Set { rate } = selected.revision().payload() else {
        return Err(FxRateError::Withdrawn {
            known_at: selected.revision().known_at(),
        });
    };
    Ok(SelectedFxRate {
        coordinate: stream.coordinate(),
        revision: selected.revision(),
        rate,
        as_of,
    })
}

/// Selected positive rate for one exact coordinate and cutoff.
#[derive(Clone, Copy)]
pub struct SelectedFxRate<'rates> {
    coordinate: &'rates FxRateCoordinate,
    revision: &'rates FxRateRevision,
    rate: FxRate,
    as_of: KnowledgeTime,
}

impl fmt::Debug for SelectedFxRate<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SelectedFxRate")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field("rate", &self.rate)
            .field("as_of", &self.as_of)
            .finish()
    }
}

impl<'rates> SelectedFxRate<'rates> {
    #[must_use]
    pub const fn coordinate(self) -> &'rates FxRateCoordinate {
        self.coordinate
    }

    #[must_use]
    pub const fn revision(self) -> &'rates FxRateRevision {
        self.revision
    }

    #[must_use]
    pub const fn rate(self) -> FxRate {
        self.rate
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }
}

/// Why one exact directional FX coordinate did not select a rate.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FxRateError {
    #[error("FX registry has no exact directional coordinate {coordinate:?}")]
    MissingCoordinate { coordinate: FxRateCoordinate },
    #[error("FX rate is unavailable at cutoff {as_of}")]
    UnavailableAtCutoff { as_of: KnowledgeTime },
    #[error("FX rate was withdrawn by revision at {known_at}")]
    Withdrawn { known_at: KnowledgeTime },
}
