use std::fmt;

use rust_decimal::Decimal;

use crate::{
    AnalyticalPolarity, CivilDate, Currency, EconomicTime, EconomicValidity, FxRateBasis,
    KnowledgeTime, MappedMonetaryObservation, MonetaryTranslation, Money, MoneyProductError,
    PeriodRatePolicyId, ResolvedEconomicTime, TimedMonetaryObservation, VendorCurrencyScale,
    VendorDecimal,
};

use super::{CurrencyResolutionCoordinate, CurrencyResolutionRevision};

#[derive(Debug, Clone, Copy)]
enum ResolvedFxBasis<'profile> {
    InstantClosing {
        date: CivilDate,
    },
    ExactPeriod {
        start: CivilDate,
        end: CivilDate,
        rate_policy: &'profile PeriodRatePolicyId,
    },
}

impl<'profile> ResolvedFxBasis<'profile> {
    fn for_timed_observation(
        timed: TimedMonetaryObservation<'profile, '_>,
    ) -> ResolvedFxBasis<'profile> {
        match (timed.resolved_time().time(), timed.monetary().translation()) {
            (EconomicTime::Instant { date }, MonetaryTranslation::InstantClosing) => {
                ResolvedFxBasis::InstantClosing { date }
            }
            (EconomicTime::Duration { period }, MonetaryTranslation::Duration { rate_policy }) => {
                ResolvedFxBasis::ExactPeriod {
                    start: period.start(),
                    end: period.end(),
                    rate_policy,
                }
            }
            _ => unreachable!("economic-time resolution certifies the mapping's temporal shape"),
        }
    }

    fn to_rate_basis(self) -> FxRateBasis {
        match self {
            Self::InstantClosing { date } => FxRateBasis::instant_closing(date),
            Self::ExactPeriod {
                start,
                end,
                rate_policy,
            } => FxRateBasis::exact_period(start, end, rate_policy.clone())
                .expect("resolved monetary periods are ordered"),
        }
    }
}

/// A unique latest-known currency resolution for one source coordinate.
#[derive(Clone, Copy)]
pub struct ResolvedCurrency<'resolutions, 'profile, 'observation> {
    coordinate: &'resolutions CurrencyResolutionCoordinate,
    revision: &'resolutions CurrencyResolutionRevision,
    currency: Currency,
    validity: EconomicValidity,
    as_of: KnowledgeTime,
    timed: TimedMonetaryObservation<'profile, 'observation>,
    fx_basis: ResolvedFxBasis<'profile>,
}

impl fmt::Debug for ResolvedCurrency<'_, '_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ResolvedCurrency")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field("currency", &self.currency)
            .field("validity", &self.validity)
            .field("as_of", &self.as_of)
            .field("fx_basis", &self.fx_basis)
            .finish()
    }
}

impl<'resolutions, 'profile, 'observation> ResolvedCurrency<'resolutions, 'profile, 'observation> {
    pub(super) fn new(
        coordinate: &'resolutions CurrencyResolutionCoordinate,
        revision: &'resolutions CurrencyResolutionRevision,
        currency: Currency,
        validity: EconomicValidity,
        timed: TimedMonetaryObservation<'profile, 'observation>,
    ) -> Self {
        Self {
            coordinate,
            revision,
            currency,
            validity,
            as_of: timed.resolved_time().as_of(),
            timed,
            fx_basis: ResolvedFxBasis::for_timed_observation(timed),
        }
    }

    #[must_use]
    pub const fn coordinate(self) -> &'resolutions CurrencyResolutionCoordinate {
        self.coordinate
    }

    #[must_use]
    pub const fn revision(self) -> &'resolutions CurrencyResolutionRevision {
        self.revision
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn validity(self) -> EconomicValidity {
        self.validity
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }

    #[must_use]
    pub const fn decimal(self) -> &'observation VendorDecimal {
        self.timed.monetary().decimal()
    }

    #[must_use]
    pub const fn display_scale(self) -> VendorCurrencyScale {
        self.timed.monetary().display_scale()
    }

    #[must_use]
    pub const fn mapped_observation(self) -> MappedMonetaryObservation<'profile, 'observation> {
        self.timed.monetary()
    }

    #[must_use]
    pub const fn resolved_time(self) -> ResolvedEconomicTime<'profile, 'observation> {
        self.timed.resolved_time()
    }

    #[must_use]
    pub fn fx_basis(self) -> FxRateBasis {
        self.fx_basis.to_rate_basis()
    }

    /// Apply validated display scale and analytical polarity.
    ///
    /// # Errors
    /// Returns [`CurrencyScaleError`] if the exact scaled amount exceeds
    /// [`Decimal`]'s range or cannot be represented without rounding.
    pub fn normalize_source_amount(
        self,
    ) -> Result<ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>, CurrencyScaleError>
    {
        let mapped = self.timed.monetary();
        let scale = mapped.display_scale();
        let factor = match scale {
            VendorCurrencyScale::Units => Decimal::ONE,
            VendorCurrencyScale::Millions => Decimal::new(1_000_000, 0),
            VendorCurrencyScale::Billions => Decimal::new(1_000_000_000, 0),
        };
        let money = Money::new(mapped.decimal().value(), self.currency)
            .checked_mul(factor)
            .map_err(|error| match error {
                MoneyProductError::Overflow { .. } => CurrencyScaleError::Overflow {
                    currency: self.currency,
                    scale,
                },
                MoneyProductError::Inexact { .. } => CurrencyScaleError::RepresentationalLoss {
                    currency: self.currency,
                    scale,
                },
            })?;
        let money = match mapped.mapping().polarity() {
            AnalyticalPolarity::Preserve => money,
            AnalyticalPolarity::Negate => -money,
        };
        Ok(ResolvedMonetaryAmount {
            resolution: self,
            money,
        })
    }
}

/// Scaled source amount bound to its selected currency-resolution evidence.
#[derive(Clone, Copy)]
pub struct ResolvedMonetaryAmount<'resolutions, 'profile, 'observation> {
    resolution: ResolvedCurrency<'resolutions, 'profile, 'observation>,
    money: Money,
}

impl fmt::Debug for ResolvedMonetaryAmount<'_, '_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ResolvedMonetaryAmount")
            .field("coordinate", &self.resolution.coordinate)
            .field("currency", &self.money.currency())
            .field("scale", &self.display_scale())
            .finish_non_exhaustive()
    }
}

impl<'resolutions, 'profile, 'observation>
    ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>
{
    #[must_use]
    pub const fn money(self) -> Money {
        self.money
    }

    #[must_use]
    pub const fn resolution(self) -> ResolvedCurrency<'resolutions, 'profile, 'observation> {
        self.resolution
    }

    #[must_use]
    pub const fn display_scale(self) -> VendorCurrencyScale {
        self.resolution.timed.monetary().display_scale()
    }
}

/// Why a resolved display-scale application could not remain exact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CurrencyScaleError {
    #[error("display scale {scale:?} overflows resolved currency {currency}")]
    Overflow {
        currency: Currency,
        scale: VendorCurrencyScale,
    },
    #[error("display scale {scale:?} loses precision in resolved currency {currency}")]
    RepresentationalLoss {
        currency: Currency,
        scale: VendorCurrencyScale,
    },
}
