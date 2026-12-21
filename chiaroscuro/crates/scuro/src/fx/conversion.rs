use std::fmt;

use super::{FxRateBasis, FxRateCoordinate, FxSeriesId, SelectedFxRate};
use crate::{Currency, KnowledgeTime, Money, MoneyProductError, ResolvedMonetaryAmount};

/// Initial canonical-currency policy: admit USD without consulting FX data.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct UsdOnlyCurrencyPolicy {
    _private: (),
}

impl UsdOnlyCurrencyPolicy {
    #[must_use]
    pub const fn new() -> Self {
        Self { _private: () }
    }

    #[must_use]
    pub const fn canonical_currency(self) -> Currency {
        Currency::USD
    }

    /// Admit an already-USD amount to the canonical monetary path.
    ///
    /// # Errors
    /// Returns [`UsdOnlyCurrencyError::FxUnavailable`] for every non-USD
    /// source. This policy never fabricates, substitutes, or defaults an FX
    /// rate.
    pub fn normalize<'resolutions, 'profile, 'observation>(
        self,
        source: ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>,
    ) -> Result<UsdMonetaryAmount<'resolutions, 'profile, 'observation>, UsdOnlyCurrencyError> {
        match CurrencyConversion::new(source, self.canonical_currency()) {
            CurrencyConversion::Identity(source) => Ok(UsdMonetaryAmount { source }),
            CurrencyConversion::RequiresRate(required) => {
                Err(UsdOnlyCurrencyError::FxUnavailable {
                    source_currency: required.source().money().currency(),
                })
            }
        }
    }
}

/// A normalized monetary amount proven to be in canonical USD.
#[derive(Clone, Copy)]
pub struct UsdMonetaryAmount<'resolutions, 'profile, 'observation> {
    source: ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>,
}

impl fmt::Debug for UsdMonetaryAmount<'_, '_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("UsdMonetaryAmount")
            .field("source", &self.source)
            .finish()
    }
}

impl<'resolutions, 'profile, 'observation> UsdMonetaryAmount<'resolutions, 'profile, 'observation> {
    #[must_use]
    pub const fn money(self) -> Money {
        self.source.money()
    }

    #[must_use]
    pub const fn source(self) -> ResolvedMonetaryAmount<'resolutions, 'profile, 'observation> {
        self.source
    }
}

/// Why the initial USD-only policy could not admit a monetary amount.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum UsdOnlyCurrencyError {
    #[error("FX conversion from {source_currency} to canonical USD is unavailable")]
    FxUnavailable { source_currency: Currency },
}

/// Whether a monetary amount needs a directional rate to reach its target.
#[derive(Debug, Clone, Copy)]
pub enum CurrencyConversion<'resolutions, 'profile, 'observation> {
    /// The source already has the target currency. No FX evidence is involved.
    Identity(ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>),
    /// A selected rate for this exact direction must be applied.
    RequiresRate(RequiredFxConversion<'resolutions, 'profile, 'observation>),
}

impl<'resolutions, 'profile, 'observation>
    CurrencyConversion<'resolutions, 'profile, 'observation>
{
    #[must_use]
    pub fn new(
        source: ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>,
        target: Currency,
    ) -> Self {
        if source.money().currency() == target {
            Self::Identity(source)
        } else {
            Self::RequiresRate(RequiredFxConversion { source, target })
        }
    }
}

/// A non-identity currency conversion awaiting one selected directional rate.
#[derive(Debug, Clone, Copy)]
pub struct RequiredFxConversion<'resolutions, 'profile, 'observation> {
    source: ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>,
    target: Currency,
}

impl<'resolutions, 'profile, 'observation>
    RequiredFxConversion<'resolutions, 'profile, 'observation>
{
    #[must_use]
    pub const fn source(self) -> ResolvedMonetaryAmount<'resolutions, 'profile, 'observation> {
        self.source
    }

    #[must_use]
    pub const fn target(self) -> Currency {
        self.target
    }

    /// Bind this conversion direction and required temporal basis to a series.
    #[must_use]
    pub fn coordinate(self, series: FxSeriesId) -> FxRateCoordinate {
        FxRateCoordinate::for_required(series, self)
    }

    /// Apply an already-selected rate without rounding.
    ///
    /// # Errors
    /// Returns [`FxConversionError`] when `selected` has another direction,
    /// temporal basis, or causal cutoff, the exact product exceeds
    /// [`rust_decimal::Decimal`]'s magnitude, or the exact value needs more
    /// precision than [`rust_decimal::Decimal`] can represent.
    pub fn apply<'rates>(
        self,
        selected: SelectedFxRate<'rates>,
    ) -> Result<AppliedFxConversion<'resolutions, 'profile, 'observation, 'rates>, FxConversionError>
    {
        let coordinate = selected.coordinate();
        let actual_source = coordinate.source();
        let actual_target = coordinate.target();
        let expected_source = self.source.money().currency();
        if actual_source != expected_source || actual_target != self.target {
            return Err(FxConversionError::RateDirectionMismatch {
                expected_source,
                expected_target: self.target,
                actual_source,
                actual_target,
            });
        }
        let expected_basis = self.source.resolution().fx_basis();
        if coordinate.basis() != &expected_basis {
            return Err(FxConversionError::RateBasisMismatch {
                expected: expected_basis,
                actual: coordinate.basis().clone(),
            });
        }
        let source_as_of = self.source.resolution().as_of();
        if selected.as_of() != source_as_of {
            return Err(FxConversionError::CutoffMismatch {
                source_as_of,
                rate_as_of: selected.as_of(),
            });
        }

        let converted = self
            .source
            .money()
            .checked_mul(selected.rate().value())
            .map_err(|error| match error {
                MoneyProductError::Overflow { .. } => FxConversionError::Overflow {
                    source_currency: expected_source,
                    target_currency: self.target,
                },
                MoneyProductError::Inexact { .. } => FxConversionError::RepresentationalLoss {
                    source_currency: expected_source,
                    target_currency: self.target,
                },
            })?;
        Ok(AppliedFxConversion {
            source: self.source,
            target: Money::new(converted.amount(), self.target),
            selected,
        })
    }
}

/// Exact converted amount together with the selected evidence that produced it.
#[derive(Clone, Copy)]
pub struct AppliedFxConversion<'resolutions, 'profile, 'observation, 'rates> {
    source: ResolvedMonetaryAmount<'resolutions, 'profile, 'observation>,
    target: Money,
    selected: SelectedFxRate<'rates>,
}

impl fmt::Debug for AppliedFxConversion<'_, '_, '_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("AppliedFxConversion")
            .field("source_currency", &self.source.money().currency())
            .field("target_currency", &self.target.currency())
            .field("selected", &self.selected)
            .finish_non_exhaustive()
    }
}

impl<'resolutions, 'profile, 'observation, 'rates>
    AppliedFxConversion<'resolutions, 'profile, 'observation, 'rates>
{
    #[must_use]
    pub const fn source(self) -> ResolvedMonetaryAmount<'resolutions, 'profile, 'observation> {
        self.source
    }

    #[must_use]
    pub const fn target(self) -> Money {
        self.target
    }

    #[must_use]
    pub const fn selected_rate(self) -> SelectedFxRate<'rates> {
        self.selected
    }
}

/// Why a selected directional rate could not be applied exactly.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FxConversionError {
    #[error(
        "FX rate direction is {actual_source} to {actual_target}; expected {expected_source} to {expected_target}"
    )]
    RateDirectionMismatch {
        expected_source: Currency,
        expected_target: Currency,
        actual_source: Currency,
        actual_target: Currency,
    },
    #[error("FX rate basis {actual:?} does not match required source basis {expected:?}")]
    RateBasisMismatch {
        expected: FxRateBasis,
        actual: FxRateBasis,
    },
    #[error("FX rate cutoff {rate_as_of} does not match source cutoff {source_as_of}")]
    CutoffMismatch {
        source_as_of: KnowledgeTime,
        rate_as_of: KnowledgeTime,
    },
    #[error(
        "FX conversion from {source_currency} to {target_currency} exceeds Decimal's magnitude range"
    )]
    Overflow {
        source_currency: Currency,
        target_currency: Currency,
    },
    #[error(
        "FX conversion from {source_currency} to {target_currency} is not exactly representable without rounding"
    )]
    RepresentationalLoss {
        source_currency: Currency,
        target_currency: Currency,
    },
}
