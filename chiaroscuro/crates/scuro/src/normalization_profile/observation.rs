use std::fmt;

use crate::{
    CurrencyResolutionError, CurrencyScaleError, EconomicTimeResolutionError,
    EntityBindingResolutionError, ExcludedObservation, KnowledgeTime,
    MappedMonetaryObservationError, MappedObservation, ResolvedEntityBinding, UsdMonetaryAmount,
    UsdOnlyCurrencyError, UsdOnlyCurrencyPolicy,
};

use super::{InitialUsdNormalizationProfileAt, NormalizationProfileId};

/// Selected profile disposition bound to one source observation.
#[derive(Clone, Copy)]
pub enum ProfileObservationDisposition<'profile, 'observation> {
    Mapped(ProfileMappedObservation<'profile, 'observation>),
    Excluded(ProfileExcludedObservation<'profile, 'observation>),
}

impl fmt::Debug for ProfileObservationDisposition<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mapped(mapped) => formatter.debug_tuple("Mapped").field(mapped).finish(),
            Self::Excluded(excluded) => formatter.debug_tuple("Excluded").field(excluded).finish(),
        }
    }
}

/// Mapped source observation bound to one selected profile.
#[derive(Clone, Copy)]
pub struct ProfileMappedObservation<'profile, 'observation> {
    selected: InitialUsdNormalizationProfileAt<'profile>,
    mapped: MappedObservation<'profile, 'observation>,
}

impl fmt::Debug for ProfileMappedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ProfileMappedObservation")
            .field("profile_id", &self.selected.id)
            .field("mapped", &self.mapped)
            .finish()
    }
}

impl<'profile, 'observation> ProfileMappedObservation<'profile, 'observation> {
    pub(super) const fn new(
        selected: InitialUsdNormalizationProfileAt<'profile>,
        mapped: MappedObservation<'profile, 'observation>,
    ) -> Self {
        Self { selected, mapped }
    }

    #[must_use]
    pub const fn profile_id(self) -> NormalizationProfileId {
        self.selected.id
    }

    /// Resolve the complete initial USD-only normalization path.
    ///
    /// # Errors
    /// Returns [`InitialUsdObservationError`] at the first failed policy
    /// boundary. No fallback coordinate, currency, or cutoff is consulted.
    pub fn resolve_usd(
        self,
    ) -> Result<InitialUsdObservation<'profile, 'observation>, InitialUsdObservationError> {
        let resolved_time = self
            .selected
            .profile
            .economic_times
            .resolve(self.mapped, self.selected.as_of)?;
        let binding = self
            .selected
            .profile
            .entity_bindings
            .resolve(resolved_time)?;
        let monetary = resolved_time.into_monetary()?;
        let currency = self
            .selected
            .profile
            .currency_resolutions
            .resolve(monetary)?;
        let source = currency.normalize_source_amount()?;
        let amount = UsdOnlyCurrencyPolicy::new().normalize(source)?;
        Ok(InitialUsdObservation {
            selected: self.selected,
            binding,
            amount,
        })
    }
}

/// Explicit exclusion bound to the selected profile that chose it.
#[derive(Clone, Copy)]
pub struct ProfileExcludedObservation<'profile, 'observation> {
    selected: InitialUsdNormalizationProfileAt<'profile>,
    excluded: ExcludedObservation<'profile, 'observation>,
}

impl fmt::Debug for ProfileExcludedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ProfileExcludedObservation")
            .field("profile_id", &self.selected.id)
            .field("excluded", &self.excluded)
            .finish()
    }
}

impl<'profile, 'observation> ProfileExcludedObservation<'profile, 'observation> {
    pub(super) const fn new(
        selected: InitialUsdNormalizationProfileAt<'profile>,
        excluded: ExcludedObservation<'profile, 'observation>,
    ) -> Self {
        Self { selected, excluded }
    }

    #[must_use]
    pub const fn profile_id(self) -> NormalizationProfileId {
        self.selected.id
    }

    #[must_use]
    pub const fn excluded(self) -> ExcludedObservation<'profile, 'observation> {
        self.excluded
    }
}

/// Fully resolved initial-profile monetary observation in canonical USD.
#[derive(Clone, Copy)]
pub struct InitialUsdObservation<'profile, 'observation> {
    selected: InitialUsdNormalizationProfileAt<'profile>,
    binding: ResolvedEntityBinding<'profile, 'profile, 'observation>,
    amount: UsdMonetaryAmount<'profile, 'profile, 'observation>,
}

impl fmt::Debug for InitialUsdObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("InitialUsdObservation")
            .field("profile_id", &self.selected.id)
            .field("binding", &self.binding)
            .field("amount", &self.amount)
            .finish()
    }
}

impl<'profile, 'observation> InitialUsdObservation<'profile, 'observation> {
    #[must_use]
    pub const fn profile_id(self) -> NormalizationProfileId {
        self.selected.id
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.selected.as_of
    }

    #[must_use]
    pub const fn binding(self) -> ResolvedEntityBinding<'profile, 'profile, 'observation> {
        self.binding
    }

    #[must_use]
    pub const fn amount(self) -> UsdMonetaryAmount<'profile, 'profile, 'observation> {
        self.amount
    }
}

/// Layered failure from the initial USD-only observation path.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InitialUsdObservationError {
    #[error(transparent)]
    EconomicTime(#[from] EconomicTimeResolutionError),
    #[error(transparent)]
    EntityBinding(#[from] EntityBindingResolutionError),
    #[error(transparent)]
    Monetary(#[from] MappedMonetaryObservationError),
    #[error(transparent)]
    CurrencyResolution(#[from] CurrencyResolutionError),
    #[error(transparent)]
    CurrencyScale(#[from] CurrencyScaleError),
    #[error(transparent)]
    CurrencyPolicy(#[from] UsdOnlyCurrencyError),
}
