use std::fmt;

use crate::{
    CivilDate, KnowledgeTime, MappedMonetaryObservation, MappedMonetaryObservationError,
    MappedObservation, MetricTemporalShape, VendorPeriodId,
};

use super::{
    EconomicTime, EconomicTimeCoordinate, EconomicTimeCoordinateRef, EconomicTimePayload,
    EconomicTimeRevision, EconomicTimeSelection, EconomicTimes,
};

pub(super) fn resolve<'profile, 'observation>(
    registry: &'profile EconomicTimes,
    mapped: MappedObservation<'profile, 'observation>,
    as_of: KnowledgeTime,
) -> Result<ResolvedEconomicTime<'profile, 'observation>, EconomicTimeResolutionError> {
    let observation = mapped.observation();
    let observed_at = observation.statement().source().observed_at();
    if observed_at > as_of {
        return Err(EconomicTimeResolutionError::SourceAfterCutoff { observed_at, as_of });
    }
    let coordinate = EconomicTimeCoordinateRef::for_observation(observation);
    let stream = registry.stream_for(coordinate).ok_or_else(|| {
        EconomicTimeResolutionError::MissingCoordinate {
            coordinate: EconomicTimeCoordinate::from_ref(coordinate),
        }
    })?;
    let EconomicTimeSelection::Available(selected) = stream.latest_known_at(as_of) else {
        return Err(EconomicTimeResolutionError::UnavailableAtCutoff { as_of });
    };
    let EconomicTimePayload::Set { time } = selected.revision().payload() else {
        return Err(EconomicTimeResolutionError::Withdrawn {
            known_at: selected.revision().known_at(),
        });
    };
    let required = mapped.mapping().measurement().temporal_shape();
    let actual = time.temporal_shape();
    if required != actual {
        return Err(EconomicTimeResolutionError::TemporalShapeMismatch { required, actual });
    }
    if let Some(source_end) = observation.period().period_end()
        && source_end != time.end()
    {
        return Err(EconomicTimeResolutionError::PeriodEndMismatch {
            period: observation.period().id().clone(),
            source_end,
            resolved_end: time.end(),
        });
    }
    Ok(ResolvedEconomicTime {
        coordinate: stream.coordinate(),
        revision: selected.revision(),
        mapped,
        time,
        as_of,
    })
}

/// Exact economic time bound to its mapped source and selected evidence.
#[derive(Clone, Copy)]
pub struct ResolvedEconomicTime<'profile, 'observation> {
    coordinate: &'profile EconomicTimeCoordinate,
    revision: &'profile EconomicTimeRevision,
    mapped: MappedObservation<'profile, 'observation>,
    time: EconomicTime,
    as_of: KnowledgeTime,
}

impl fmt::Debug for ResolvedEconomicTime<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ResolvedEconomicTime")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field(
                "analytical_metric",
                &self.mapped.mapping().analytical_metric(),
            )
            .field("time", &self.time)
            .field("as_of", &self.as_of)
            .finish_non_exhaustive()
    }
}

impl<'profile, 'observation> ResolvedEconomicTime<'profile, 'observation> {
    #[must_use]
    pub const fn coordinate(self) -> &'profile EconomicTimeCoordinate {
        self.coordinate
    }

    #[must_use]
    pub const fn revision(self) -> &'profile EconomicTimeRevision {
        self.revision
    }

    #[must_use]
    pub const fn mapped_observation(self) -> MappedObservation<'profile, 'observation> {
        self.mapped
    }

    #[must_use]
    pub const fn time(self) -> EconomicTime {
        self.time
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }

    /// Require a currency-valued monetary source while preserving time proof.
    ///
    /// # Errors
    /// Returns [`MappedMonetaryObservationError`] when the mapped source cannot
    /// enter the monetary path.
    pub fn into_monetary(
        self,
    ) -> Result<TimedMonetaryObservation<'profile, 'observation>, MappedMonetaryObservationError>
    {
        let monetary = self.mapped.into_monetary()?;
        Ok(TimedMonetaryObservation {
            resolved_time: self,
            monetary,
        })
    }
}

/// A mapped monetary observation carrying selected exact economic time.
#[derive(Clone, Copy)]
pub struct TimedMonetaryObservation<'profile, 'observation> {
    resolved_time: ResolvedEconomicTime<'profile, 'observation>,
    monetary: MappedMonetaryObservation<'profile, 'observation>,
}

impl fmt::Debug for TimedMonetaryObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("TimedMonetaryObservation")
            .field("resolved_time", &self.resolved_time)
            .field("monetary", &self.monetary)
            .finish()
    }
}

impl<'profile, 'observation> TimedMonetaryObservation<'profile, 'observation> {
    #[must_use]
    pub const fn resolved_time(self) -> ResolvedEconomicTime<'profile, 'observation> {
        self.resolved_time
    }

    #[must_use]
    pub const fn monetary(self) -> MappedMonetaryObservation<'profile, 'observation> {
        self.monetary
    }
}

/// Why one mapped observation did not resolve to exact economic time.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EconomicTimeResolutionError {
    #[error("vendor source observed at {observed_at} is unavailable at cutoff {as_of}")]
    SourceAfterCutoff {
        observed_at: KnowledgeTime,
        as_of: KnowledgeTime,
    },
    #[error("economic-time profile has no exact source coordinate {coordinate:?}")]
    MissingCoordinate { coordinate: EconomicTimeCoordinate },
    #[error("economic time is unavailable at cutoff {as_of}")]
    UnavailableAtCutoff { as_of: KnowledgeTime },
    #[error("economic time was withdrawn by revision at {known_at}")]
    Withdrawn { known_at: KnowledgeTime },
    #[error("mapped metric requires {required:?} time but profile supplies {actual:?}")]
    TemporalShapeMismatch {
        required: MetricTemporalShape,
        actual: MetricTemporalShape,
    },
    #[error(
        "vendor period {period:?} ends at {source_end}, not resolved economic end {resolved_end}"
    )]
    PeriodEndMismatch {
        period: VendorPeriodId,
        source_end: CivilDate,
        resolved_end: CivilDate,
    },
}
