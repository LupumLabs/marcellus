use super::{
    CurrencyResolutionCoordinate, CurrencyResolutionCoordinateRef, CurrencyResolutionPayload,
    CurrencyResolutionSelection, CurrencyResolutions, ResolvedCurrency,
};
use crate::{EconomicTime, EconomicValidity, KnowledgeTime, TimedMonetaryObservation};

pub(super) fn resolve<'resolutions, 'profile, 'observation>(
    registry: &'resolutions CurrencyResolutions,
    timed: TimedMonetaryObservation<'profile, 'observation>,
) -> Result<ResolvedCurrency<'resolutions, 'profile, 'observation>, CurrencyResolutionError> {
    let coordinate = CurrencyResolutionCoordinateRef::for_mapped(timed.monetary());
    let resolved_time = timed.resolved_time();
    let time = resolved_time.time();
    let as_of = resolved_time.as_of();
    let stream = registry.stream_for(coordinate).ok_or_else(|| {
        CurrencyResolutionError::MissingCoordinate {
            coordinate: CurrencyResolutionCoordinate::from_ref(coordinate),
        }
    })?;
    let CurrencyResolutionSelection::Available(selected) = stream.latest_known_at(as_of) else {
        return Err(CurrencyResolutionError::UnavailableAtCutoff { as_of });
    };
    let CurrencyResolutionPayload::Resolve { currency, validity } = selected.revision().payload()
    else {
        return Err(CurrencyResolutionError::Withdrawn {
            known_at: selected.revision().known_at(),
        });
    };
    let contains = match time {
        EconomicTime::Instant { date } => validity.contains_date(date),
        EconomicTime::Duration { period } => {
            validity.contains_closed_period(period.start(), period.end())
        }
    };
    if !contains {
        return Err(CurrencyResolutionError::OutsideValidity {
            known_at: selected.revision().known_at(),
            validity: *validity,
        });
    }
    Ok(ResolvedCurrency::new(
        stream.coordinate(),
        selected.revision(),
        *currency,
        *validity,
        timed,
    ))
}

/// Why one exact source coordinate did not resolve to one currency.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CurrencyResolutionError {
    #[error("currency-resolution profile has no exact source coordinate {coordinate:?}")]
    MissingCoordinate {
        coordinate: CurrencyResolutionCoordinate,
    },
    #[error("currency resolution is unavailable at cutoff {as_of}")]
    UnavailableAtCutoff { as_of: KnowledgeTime },
    #[error("currency resolution was withdrawn by revision at {known_at}")]
    Withdrawn { known_at: KnowledgeTime },
    #[error("currency resolution selected at {known_at} has non-containing validity {validity:?}")]
    OutsideValidity {
        known_at: KnowledgeTime,
        validity: EconomicValidity,
    },
}
